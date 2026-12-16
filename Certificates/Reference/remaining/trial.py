"""Price a finite collection of maximizer bands via the exact integer leaf checker.
All inputs are derived from cover.py. Use a scratch directory with built libraries.
"""
from pathlib import Path
import sys,os,time,json,multiprocessing as mp
import numpy as np
from fractions import Fraction as Q
import cover
sys.path.insert(0,str(cover.ROOT/'bulk/screen'))
import price
def runjob(task):
    name,idx,v,limit=task
    _,count,tried,margin,root=trees.attempt((v,None,limit))
    return dict(name=name,idx=idx,leaves=count,tried=tried,margin=str(margin) if count else None,proposal=root)
def jobs(bands):
    types=[]
    tasks=[]
    for lo,hi in bands:
        m=cover.jobs(Q(lo,1000),Q(hi,1000))['families']
        for name,f in m.items():
            for idx,t in enumerate(f['subboxes']):
                box=[tuple(map(Q,t['bounds'][f'{i},{j}'])) for i,j in cover.pairs]
                for e in box:
                    if e not in types:types.append(e)
                tasks.append((f'{name}_{lo}_{hi}',idx,np.array([types.index(e) for e in box],dtype='u1')))
    assert len(types)<256
    return types,tasks
if __name__=='__main__':
    dest,n,limit,*edges=sys.argv[1:]
    v=list(map(int,edges));assert v==sorted(set(v))
    bands=list(zip(v,v[1:]))
    price.TYPES[:],tasks=jobs(bands)
    import trees
    trees.heuristic=(3.,18.,.4,0.)
    trees.init(5)
    begin=time.monotonic()
    out=[]
    with mp.get_context('fork').Pool(int(n)) as pool:
        for i,r in enumerate(pool.imap(runjob,[(name,k,a,int(limit)) for name,k,a in tasks])):
            out.append(r)
            if i+1==len(tasks) or tasks[i+1][0]!=r['name']:
                hits=[z for z in out if z['name']==r['name']]
                print(r['name'],len(hits),sum(x['leaves']>0 for x in hits),sum(x['leaves'] for x in hits),
                      np.quantile([z['proposal'] for z in hits],[0,.5,1]),round(time.monotonic()-begin,3),flush=True)
                Path(dest).write_text(json.dumps(out,indent=1)+'\n')
