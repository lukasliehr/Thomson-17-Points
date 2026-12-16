"""Build or resume disjunctive proof trees. Integer price check for acceptance."""
from domains import *
import multiprocessing as mp,ctypes as ct,time,hashlib,lzma,argparse
from collections import Counter
import trees
def libraries():
    tables=sorted({b for r in ledger for b in r['intervals']})
    price.TYPES[:]=tables
    trees.base=np.array([(table.chord(hi),table.chord(lo)+1) for lo,hi in tables],float)/1.e9
    trees.init(5)
    global polish
    polish=ct.CDLL('./proposal64.so').minimize
    polish.argtypes=trees.fast.argtypes
    polish.restype=ct.c_double
    for item in ledger:
        item['ids']=np.array([tables.index(x) for x in item['intervals']],dtype='u1')
def atomic(dest,buf):
    tmp=Path(str(dest)+'.new')
    tmp.write_bytes(buf)
    os.replace(tmp,dest)
def build(id):
    case=ledger[id];r=case['marks'];active=set(r.values())-done
    if not active:return
    trim=setup(case,active,32)
    slots=case['ids'];base=trees.base[slots];types=slots.tobytes()
    grid=np.empty_like(base);gap=(base[:,1]-base[:,0])/32
    weights=np.ones(136)
    prefix=out/f'g{id:02}'
    step=20000
    seen=leaves=skip=level=polished=0
    low=Q(1)
    wall=cpu=0.
    st=time.monotonic();ct0=time.process_time()
    spec=dict(key=case['key'],active=sorted(active))
    stack=[(np.tile(np.array([0,32],dtype='u1'),(136,1)),None,0)]
    trace=bytearray();chunks=[]
    if prefix.with_suffix('.json').exists():return
    state=prefix.with_suffix('.npz')
    if state.exists():
        with np.load(state,allow_pickle=False) as dat:
            meta=json.loads(dat['meta'].tobytes());assert meta['spec']==spec
            seen,leaves,skip,level,polished=meta['stat'];low=Q(meta['low']);wall=meta['wall'];cpu=meta['cpu']
            chunks=meta['chunks'];trace=bytearray(dat['trace'].tobytes())
            stack=[(c,v,int(n))for c,v,n in zip(dat['cuts'],dat['v'],dat['levels'],strict=True)]
    print('start',id,spec,seen,flush=True)
    hf=hashlib.sha256();last=leaves
    while stack:
        cuts,V,depth=stack.pop()
        seen+=1
        level=max(level,depth)
        if not trim(cuts):
            trace.append(253);skip+=1
        else:
            grid[:,0]=1-.5*(base[:,0]+gap*cuts[:,1])**2
            grid[:,1]=1-.5*(base[:,0]+gap*cuts[:,0])**2
            if V is None:
                v=np.empty((21,17))
                raw=trees.fast(grid.ctypes.data,v.ctypes.data,130,220,250,.025,3)
            else:
                v=V.copy()
                raw=trees.fast(grid.ctypes.data,v.ctypes.data,6,42,58,.025,0)
            ok=refined=False
            for z in range(2):
                if z:
                    if raw<-.0005:break
                    refined=True;polished+=1
                    raw=polish(grid.ctypes.data,v.ctypes.data,0,8,36,.025,0)
                if raw>0:
                    q=np.rint(v*32768)
                    if np.all(q<32768) and np.all(q>=-32768):
                        raw16=q.astype('<i2').tobytes()
                        b=trees.check(raw16,types,cuts.tobytes())
                        if b>price.U:
                            leaves+=1;low=min(low,b-price.U);trace.append(255-int(refined))
                            hf.update(raw16);ok=True;break
            if not ok:
                zz=trees.split(grid.ctypes.data,v.ctypes.data,cuts.ctypes.data,base.ctypes.data,weights.ctypes.data,3.,18.,.4,0.,32)
                if zz<0:
                    np.savez(str(prefix)+".failure",cuts=cuts,grid=grid,v=v,raw=raw)
                    print("STOP unresolved",id,seen,depth,flush=True);return
                i,j=zz%256,(zz>>8)%256
                assert i<136 and cuts[i,0]<j<cuts[i,1]
                trace.extend([i,j|(int(refined)<<6)|(int(zz>=65536)<<7)])
                for side in ([1,0] if zz>=65536 else [0,1]):
                    d=cuts.copy();d[i,side]=j;stack.append((d,v,depth+1))
        if not stack or seen%step==0:
            if leaves!=last:chunks.append([leaves,hf.hexdigest()]);last=leaves;hf=hashlib.sha256()
            assert 2*(leaves+skip)+len(stack)==seen+1 and len(trace)==2*seen-leaves-skip
            record=dict(spec=spec,stat=[seen,leaves,skip,level,polished],low=str(low),chunks=chunks,wall=round(wall+time.monotonic()-st,3),cpu=round(cpu+time.process_time()-ct0,3))
            if stack:
                with open(str(state)+'.new','wb') as f:
                    np.savez(f,meta=json.dumps(record).encode(),cuts=np.stack([u[0]for u in stack]),v=np.stack([u[1]for u in stack]),levels=np.array([u[2]for u in stack]),trace=np.frombuffer(trace,'u1'))
                os.replace(str(state)+'.new',state)
            else:
                atomic(prefix.with_suffix('.xz'),lzma.compress(trace,preset=2))
                atomic(prefix.with_suffix('.json'),json.dumps(record,indent=1).encode())
                if state.exists():state.unlink()
            print('active' if stack else 'PASS',id,record['stat'],len(stack),round(float(low),11),record['wall'],record['cpu'],flush=True)
            if stack and limit and seen>=limit:return
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('out');args.add_argument('workers',type=int);args.add_argument('--limit',type=int,default=0)
    args.add_argument('--ids',type=int,nargs='*')
    a=args.parse_args();limit=a.limit;out=Path(a.out);out.mkdir(exist_ok=True,parents=True)
    ledger=records();done={k for k,v in json.loads(Path('pilot.json').read_text()).items()if v['leaves']}
    libraries()
    order=a.ids or sorted(range(32),key=lambda j:-len(set(ledger[j]['marks'].values())-done))
    with mp.get_context('fork').Pool(a.workers) as pool:
        for _ in pool.imap_unordered(build,order):pass
    print('finished',flush=True)
