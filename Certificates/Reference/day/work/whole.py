"""Initial trials over entire marked cases. Never accepts an incomplete tree."""
import json,sys,multiprocessing as mp, time, os
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
root=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(root/'remaining'),str(root/'bulk'/'screen')]
import cover,price
def get_boxes():
    ans={}
    for tag,lo in [('vertical',395),('equatorial',380)]:
        data=cover.jobs(Q(lo,1000),Q(65,100))['families'][tag]
        for j,r in enumerate(data['subboxes']):
            key=tag[0]+str(j)
            bounds=[tuple(map(Q,r['bounds'][f'{u},{v}'])) for u,v in cover.pairs]
            if key=='e23':
                assert len(r['additions'])==1
                bounds[cover.pairs.index(cover.marks[tag])]=(Q(44,100),Q(65,100))
            ans[key]=bounds
    assert len(ans)==79
    return ans
def runjob(job):
    k,ids,b=job
    t=time.monotonic()
    _,leaves,nodes,margin,proposal=trees.attempt((ids,None,b))
    return dict(key=k,leaves=leaves,nodes=nodes,margin=str(margin) if leaves else None,root=proposal,seconds=round(time.monotonic()-t,2))
if __name__=='__main__':
    dest,n,budget=sys.argv[1:4]
    data=get_boxes()
    z=sorted(set(b for k in data for b in data[k]))
    price.TYPES[:]=z
    import trees
    trees.heuristic=(3.,18.,.4,0.)
    trees.init(5)
    jobs=[(k,np.array([z.index(a)for a in x],dtype='u1'),int(budget)) for k,x in data.items() if not sys.argv[4:] or k in sys.argv[4:]]
    if Path('broad.json').exists():
        m={s['name'][0]+str(s['idx']):s['proposal'] for s in json.load(open('broad.json'))}
        jobs.sort(key=lambda t:-m[t[0]])
    t=time.monotonic(); results={}
    with mp.get_context('fork').Pool(int(n)) as pool:
        for i,r in enumerate(pool.imap_unordered(runjob,jobs),1):
            results[r['key']]=r
            print(i,round(time.monotonic()-t,2),r,flush=True)
            Path(dest+'.tmp').write_text(json.dumps(results,indent=1)+'\n')
            os.replace(dest+'.tmp',dest)
    print('covered',sum(bool(x['leaves']) for x in results.values()),'of',len(jobs),'leaves',sum(x['leaves']for x in results.values()))
