"""Restartable scheduler. Only the independent replay can certify a final proof from these records."""
from domains import *
import engine,sqlite3,time,zlib,lzma,io,multiprocessing as mp,fcntl,argparse,traceback
from collections import defaultdict, Counter

def encode(stack):
    if not stack:return None
    b=io.BytesIO()
    np.savez(b,c=np.stack([r[0]for r in stack]),depth=np.array([r[2]for r in stack],np.int32),
         v=np.stack([r[1]if r[1]is not None else np.zeros((21,17)) for r in stack]),
         root=np.array([r[1] is None for r in stack],np.uint8))
    return zlib.compress(b.getvalue(),1)
def decode(buf):
    if not buf:return []
    with np.load(io.BytesIO(zlib.decompress(buf)),allow_pickle=False)as f:
        return [(c,None if nil else v,int(d)) for c,v,d,nil in zip(f['c'],f['v'],f['depth'],f['root'],strict=True)]
def divide(stack):
    if not stack:return []
    if len(stack)<=2:return [stack]
    # The shallowest DFS siblings can cost far more than the deeper ones.
    k=max(1,min(6,len(stack)//3))
    return [stack[k:],stack[:k]]
def push(db,id,tag,stack):
    db.execute('INSERT INTO part (g,k,front,depth) values(?,?,?,?)',(id,tag,encode(stack),min(r[2] for r in stack)))
def finish(db,id,tag,stats,tr,stack):
    children=divide(stack)
    assert db.execute('UPDATE part SET front=NULL,stats=?,trace=?,children=? WHERE g=? AND k=? AND front IS NOT NULL',
        (json.dumps(stats),tr,len(children),id,tag)).rowcount==1
    for j,ch in enumerate(children):push(db,id,tag+str(j),ch)
def begin(db,scratch):
    db.execute('CREATE TABLE IF NOT EXISTS part(g INT,k TEXT,front BLOB,depth INT,stats TEXT,trace BLOB,children INT,primary key (g,k))')
    db.execute('CREATE TABLE IF NOT EXISTS groups(g INTEGER PRIMARY KEY, spec TEXT, original INTEGER)')
    for i in engine.active_ids():
        s=engine.spec(i)
        old=db.execute('SELECT spec FROM groups WHERE g=?',(i,)).fetchone()
        if old:
            assert json.loads(old[0])==s
            continue
        name=scratch/f'g{i:02}'
        if name.with_suffix('.json').exists():
            stats=json.loads(name.with_suffix('.json').read_text());tr=lzma.decompress(name.with_suffix('.xz').read_bytes());stack=[]
        elif name.with_suffix('.npz').exists():
            with np.load(name.with_suffix('.npz'),allow_pickle=False)as data:
                stats=json.loads(data['meta'].tobytes());tr=data['trace'].tobytes()
                stack=[(c,v,int(n))for c,v,n in zip(data['cuts'],data['parents'] if 'parents' in data else data['v'],data['levels'],strict=True)]
        else:
            stats=dict(stat=[0]*5,low='1',chunks=[],cpu=0.,wall=0.,spec=s)
            tr=b'';stack=[(engine.initbox(),None,0)]
        assert stats['spec']==s
        n,l,sk,*_=stats['stat'];assert n+1==len(stack)+2*(l+sk)
        with db:
            db.execute('INSERT INTO groups values(?,?,?)',(i,json.dumps(s),n))
            push(db,i,'',[(engine.initbox(),None,0)])
            finish(db,i,'',stats,tr,stack)

def job(args):
    i,k,blob,limit,angles=args
    try:
        stats,trace,stack=engine.process(i,decode(blob),limit,angles)
        return i,k,stats,trace,encode(stack)
    except Exception:
        return i,k,dict(error=traceback.format_exc()),b'',None
def summary(db):
    result={}
    for i,s,tr,children in db.execute('SELECT g,stats,length(trace),children FROM part'):
        if i not in result:result[i]=[0,0,0,0,0,0]
        if s is None:result[i][0]+=1
        else:
            r=json.loads(s)
            for k,t in enumerate(r['stat'][:3]):result[i][k+1]+=t
            result[i][4]+=r['cpu']
            result[i][5]+=r.get('geometry',0)
    return result
def report(db,full=False):
    r=summary(db)
    if full:
        for i in sorted(r):print('%2d queue %4d nodes %9d leaves %9d skipped %7d CPU %9.1f star %6d'%(i,*r[i]))
    print('summary groups',len(r),'finished',sum(not a[0]for a in r.values()),'queue, nodes, leaves, skipped, cpu, angular',*[round(sum(a[k]for a in r.values()),2)for k in range(6)],flush=True)

def launch(a):
    parent=Path(a.db)
    db=sqlite3.connect(a.db,timeout=60)
    if a.status:
        report(db,True);return
    lock=open(a.db+'.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
    db.execute('PRAGMA journal_mode=WAL')
    db.execute('PRAGMA synchronous=FULL')
    engine.prepare(a.angles)
    begin(db,Path(a.scratch))
    report(db,True)
    with db:
        db.execute('CREATE TABLE IF NOT EXISTS mode(angle INT)')
        if not db.execute('SELECT count(*) FROM mode').fetchone()[0]:db.execute('INSERT INTO mode VALUES(?)',(int(a.angles),))
        assert db.execute('SELECT * FROM mode').fetchone()==(int(a.angles),)
    workers=a.workers;since=time.monotonic()
    pool=mp.get_context('fork').Pool(workers)
    pending={};errs=set();seen=0
    try:
        while True:
            for t,asyncjob in list(pending.items()):
                if not asyncjob.ready():continue
                del pending[t]
                i,k,stats,tr,buf=asyncjob.get()
                if 'error'in stats:
                    errs.add((i,k)); print('UNRESOLVED',i,k,stats,flush=True);continue
                with db:finish(db,i,k,stats,tr,decode(buf))
                seen+=1
                print('part',i,k,stats['stat'][:4],stats['geometry'],stats['cpu'],stats['wall'],int(time.monotonic()-since),flush=True)
                if seen%10==0:report(db)
                if not db.execute('SELECT 1 FROM part WHERE g=? AND front IS NOT NULL',(i,)).fetchone():
                    print('FINISHED',i,summary(db)[i],flush=True)
            take=workers
            if Path(a.db+'.workers').exists():take=min(workers,max(0,int(Path(a.db+'.workers').read_text())))
            if a.seconds and time.monotonic()-since>a.seconds:take=0
            if take>len(pending):
                # Prefer shallow jobs and lagging groups. No worker writes to the database.
                costs=summary(db)
                q=[(i,k,d) for (i,k,d) in db.execute('SELECT g,k,depth FROM part WHERE front IS NOT NULL') if (i,k) not in pending and (i,k) not in errs]
                load=Counter(t[0]for t in pending)
                for _ in range(min(take-len(pending),len(q))):
                    item=min(q,key=lambda x:(load[x[0]],costs[x[0]][1],x[2],len(x[1]),x[1]))
                    q.remove(item)
                    i,k,d=item;load[i]+=1
                    blob=db.execute('SELECT front FROM part WHERE g=? AND k=?',(i,k)).fetchone()[0]
                    pending[i,k]=pool.apply_async(job,((i,k,blob,a.limit,a.angles),))
            if not pending:break
            time.sleep(.25)
    finally:
        pool.close();pool.join()
    report(db,True)
    if errs:raise SystemExit('Some fragments still need work')
    if db.execute('SELECT count(*) FROM part WHERE front IS NOT NULL').fetchone()[0]:raise SystemExit('Checkpointed for resumption')
    print('ALL SEARCH TASKS COMPLETE',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--db',default='jobs.db');p.add_argument('--workers',type=int,default=16)
    p.add_argument('--angles',action='store_true');p.add_argument('--status',action='store_true')
    p.add_argument('--scratch',default='groups');p.add_argument('--limit',type=int,default=18000)
    p.add_argument('--seconds',type=int,default=0)
    launch(p.parse_args())
