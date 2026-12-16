"""Finite two-child interval trees. Store the unresolved keys and leaf counts only."""
import os,sys,ctypes as ct,multiprocessing as mp,time
from pathlib import Path
import numpy as np
from price import decode, kernel, TYPES, U, table
if not __debug__: raise RuntimeError('Assertions required')
DP=5
STEPS=1<<DP
heuristic=(1.25,18.,0.,0.)
base=np.array([(table.chord(hi),table.chord(lo)+1) for lo,hi in TYPES],float)/1.e9
def init(d):
    global check,fast,split,ranks,weights
    check,_,_,ranks=kernel(d,DP,'stable')
    lib=ct.CDLL(f'./simd17_{d}.so')
    fast=lib.minimize
    fast.restype=ct.c_double
    fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    split=lib.choose
    split.restype=ct.c_int
    split.argtypes=[ct.c_void_p]*5+[ct.c_double]*4+[ct.c_int]
    weights=np.ones(136)
def attempt(job):
    row,d,budget=job
    slots=decode(row,d)[0] if isinstance(row,bytes) else row
    types=slots.tobytes()
    grid=base[slots]
    root=0.; nodes=leaves=0
    worst=U+1
    cuts=np.tile(np.array([0,STEPS],dtype='u1'),(136,1))
    def visit(V):
        nonlocal root,nodes,leaves,worst
        if nodes>=budget:return False
        nodes+=1
        g=np.ascontiguousarray(1-.5*(grid[:,:1]+(grid[:,1:]-grid[:,:1])*cuts[:,::-1]/STEPS)**2)
        if V is None:
            V=np.empty((sum(ranks),17))
            value=fast(g.ctypes.data,V.ctypes.data,130,220,250,.025,3)
            root=value
        else:
            V=V.copy()
            value=fast(g.ctypes.data,V.ctypes.data,6,56,78,.025,0)
        if value>0:
            q=np.rint(V*32768)
            if np.all(q<32768) and np.all(q>=-32768):
                b=check(q.astype('<i2').tobytes(),types,cuts.tobytes())
                if b>U:
                    worst=min(worst,b)
                    leaves+=1
                    return True
        z=split(g.ctypes.data,V.ctypes.data,cuts.ctypes.data,grid.ctypes.data,weights.ctypes.data,*heuristic,STEPS)
        if z<0:return False
        p,j=z%256,(z>>8)%256
        assert p<136 and cuts[p,0]<j<cuts[p,1]
        for side in ([0,1] if z>=65536 else [1,0]):
            old=cuts[p,side]
            cuts[p,side]=j
            if not visit(V):return False
            cuts[p,side]=old
        return True
    ok=visit(None)
    if ok: assert 2*leaves-1==nodes
    return row,(leaves if ok else 0),nodes,worst-U,root
if __name__=='__main__':
    source,dest,n,degree,limit=sys.argv[1:]
    init(int(degree))
    t=time.time()
    with mp.get_context('fork').Pool(int(n)) as pool:
        for i in range(7):
            data=Path(f'{source}{i}.g6').read_bytes()
            assert len(data)%25==0
            left=leaves=nodes=0;worst=1
            with open(f'{dest}{i}.g6','wb') as stream,open(f'{dest}{i}.tsv','w') as log:
                for row,count,nodes0,margin,obj in pool.imap(attempt,((data[p:p+25],i,int(limit)) for p in range(0,len(data),25))):
                    nodes+=nodes0
                    if count:
                        leaves+=count
                        worst=min(worst,margin)
                    else:
                        stream.write(row)
                        left+=1
                    print(row[:-1].decode(),count,nodes0,obj,file=log,sep='\t')
            print(i,'input',len(data)//25,'nodes tried',nodes,'leaves accepted',leaves,'left',left,'min margin',worst,'elapsed',round(time.time()-t,2),flush=True)
