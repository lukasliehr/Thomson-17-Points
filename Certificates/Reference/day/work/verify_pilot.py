"""Recompute the complete marked comparisons used by the grouped search."""
import json,sys,multiprocessing as mp,time
from pathlib import Path
from fractions import Fraction as Q
import whole,numpy as np
from domains import *
def verify(n):
    recs=json.loads(HERE.joinpath('pilot.json').read_text())
    valid={k:r for k,r in recs.items() if r['leaves']}
    boxes=whole.get_boxes()
    cells=sorted(set(b for k in boxes for b in boxes[k]))
    price.TYPES[:]=cells
    import trees
    whole.trees=trees
    trees.base=np.array([(table.chord(hi),table.chord(lo)+1) for lo,hi in cells],float)/1.e9
    price.kernel.cache_clear()
    trees.init(5); trees.heuristic=(3.,18.,.4,0.)
    jobs=[]
    for k,r in valid.items():
        assert r['key']==k and r['nodes']==2*r['leaves']-1 and Q(r['margin'])>0
        jobs.append((k,np.array([cells.index(x)for x in boxes[k]],dtype='u1'),r['nodes']))
    jobs.sort(key=lambda t:-t[-1])
    start=time.monotonic()
    count=leaves=0
    with mp.get_context('fork').Pool(n)as pool:
        for t in pool.imap_unordered(whole.runjob,jobs):
            k=t['key'];r=valid[k]
            assert t['leaves']==r['leaves'] and t['margin']==r['margin'],(k,r,t)
            count+=1;leaves+=t['leaves']
            print('verified',k,t['leaves'],t['margin'],flush=True)
    assert count==len(valid)==28
    print('PASS initial marked cases',count,'leaves',leaves,'elapsed',round(time.monotonic()-start,1))
if __name__=='__main__':verify(int(sys.argv[1]))
