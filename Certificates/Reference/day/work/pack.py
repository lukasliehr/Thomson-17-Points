"""Pack the actual split trees; worker hints and outstanding frontiers are not certificates."""
from domains import *
import sqlite3,lzma,hashlib,time,argparse
from collections import defaultdict
def save(p,buf):
    tmp=Path(str(p)+'.tmp');tmp.write_bytes(buf);os.replace(tmp,p)
def pack(dbfile,dest,partial=False):
    db=sqlite3.connect('file:'+dbfile+'?mode=ro',uri=True)
    db.execute('BEGIN')
    dest.mkdir(exist_ok=True,parents=True)
    angles=db.execute('SELECT angle FROM mode').fetchone()[0]
    groups={i:(json.loads(s),n) for i,s,n in db.execute('SELECT * FROM groups')}
    done={k for k,v in json.loads(HERE.joinpath('pilot.json').read_text()).items() if v['leaves']}
    data=records()
    assert set(groups)=={i for i,g in enumerate(data) if set(g['marks'].values())-done}
    total=[0,0,0,0];cpu=0;worst=Q(1)
    count=0
    for i,(spec,original) in sorted(groups.items()):
        assert spec==dict(key=data[i]['key'],active=sorted(set(data[i]['marks'].values())-done))
        pending=db.execute('SELECT count(*) FROM part WHERE g=? AND front IS NOT NULL',(i,)).fetchone()[0]
        if pending and not partial:
            print('not complete',i,pending);continue
        output=bytearray();tasks=[]
        tally=[0,0,0,0];score=Q(1);sec=0.
        expected=[''];front=0
        # A part is a prefix of a depth-first traversal over an ordered stack.
        # Its children partition the remaining stack in visit order.
        for k,r,t,c in db.execute('SELECT k,stats,trace,children FROM part WHERE g=? ORDER BY k',(i,)):
            assert expected.pop()==k
            if r is None:
                assert partial
                tasks.append([k,None])
                front+=1
                continue
            r=json.loads(r)
            n,l,u,h,j=r['stat']
            assert n>=0 and l>=0 and u>=0 and l+u<=n and len(t)==2*n-l-u
            if k=='':assert n==original
            assert c in (0,1,2)
            assert all(x>0 for x,_ in r['chunks'])
            assert (r['chunks'][-1][0]if r['chunks']else 0)==l
            s=Q(r['low']);assert s>0;score=min(score,s)
            sec+=r['cpu']
            for ix,v in enumerate((n,l,u,r.get('geometry',0))):tally[ix]+=v
            tasks.append([k,[n,l,u,h,j,r['low'],r['chunks'],c]])
            output.extend(t)
            for x in reversed(range(c)):expected.append(k+str(x))
        assert not expected and front==pending
        if not pending:assert 2*(tally[1]+tally[2])==tally[0]+1
        meta=dict(spec=spec,angles=angles,initial=original,parts=tasks,pending=pending,tally=tally,low=str(score),cpu=round(sec,3),digest=hashlib.sha256(output).hexdigest())
        save(dest/f'g{i:02}.xz',lzma.compress(output,preset=2))
        save(dest/f'g{i:02}.json',(json.dumps(meta,separators=(',',':'))+'\n').encode())
        for j,k in enumerate(tally):total[j]+=k
        worst=min(worst,score);cpu+=sec;count+=1
        print('packed',i,'pending',pending,tally,round(sec,2),str(score),flush=True)
    print('packed groups',count,len(groups),'totals',total,'cpu seconds',round(cpu,2),'min margin',worst,flush=True)
    if not partial:assert count==len(groups)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--db',default='jobs.db')
    p.add_argument('--partial',action='store_true')
    p.add_argument('dest',type=Path)
    a=p.parse_args()
    pack(a.db,a.dest,a.partial)
