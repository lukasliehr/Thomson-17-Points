"""Rebuild all successful trees without storing numerical factors or retrying failed searches.
Every unpriced key must have an explicit embedding in the checked diagonal family.
"""
import json,sys,time
import multiprocessing as mp
from collections import Counter
from pathlib import Path
from fractions import Fraction as Q
import price
import trees
from partition import verify
if not __debug__: raise RuntimeError('Assertions required')
def keys(prefix):
    dct={}
    for d in range(7):
        raw=Path(f'{prefix}{d}.g6').read_bytes()
        assert len(raw)%25==0
        for offset in range(0,len(raw),25):
            k=raw[offset:offset+25]
            assert k[-1]==10 and k not in dct
            dct[k]=d
    return dct
def job(arg):
    mode,key,d=arg
    # Mixed short and long branches, with the expensive jobs first in the queue.
    trees.heuristic=(3.,18.,.4,0.) if mode==2 else (1.25,18.,0.,0.)
    row,count,nodes,margin,_=trees.attempt((key,d,[4095,12543,280001][mode]))
    assert row==key and count>0 and margin>0,(key,mode,nodes)
    return mode,count,margin
def main():
    n=int(sys.argv[1])
    top,mid,hard=map(keys,('top','reduced','last'))
    targets=json.loads(Path('targets.json').read_text())
    skipped=set()
    for rec in targets:
        key=rec['key'].encode()+b'\n'
        assert key not in skipped and top[key]==rec['deficit'] and rec['missing']==[]
        verify(rec)
        skipped.add(key)
    assert len(skipped)==33
    start=time.monotonic()
    stats=Counter()
    for tight in [True,False]:
        price.TYPES[4]=(price.TYPES[4][0],Q(1,4) if tight else Q(295,1000))
        price.kernel.cache_clear()
        trees.base=price.np.array([(price.table.chord(hi),price.table.chord(lo)+1) for lo,hi in price.TYPES],float)/1.e9
        trees.init(5)
        tasks=[]
        for key,d in top.items():
            if key in skipped or (key in mid)!=tight:continue
            mode=2 if key in hard else int(tight)
            tasks.append((mode,key,d))
        tasks.sort(key=lambda t:(-t[0],t[2],t[1]))
        with mp.get_context('fork').Pool(n) as pool:
            least=Q(1);leaves=0
            for i,(mode,count,margin) in enumerate(pool.imap_unordered(job,tasks),1):
                stats['graphs',mode]+=1
                stats['leaves',mode]+=count
                leaves+=count
                least=min(least,margin)
                if i%100==0 or (tight and i%5==0):print('completed',i,'of',len(tasks),'elapsed',round(time.monotonic()-start,1),flush=True)
        print('PASS tight =' ,tight,'trees',len(tasks),'leaves',leaves,'minimum excess',least,'elapsed',round(time.monotonic()-start,1),flush=True)
    assert sum(stats['graphs',j] for j in range(3))+len(skipped)==len(top)
    print('PASS forwarded',len(top),'trees',stats,'candidate and diagonal records',len(skipped))
if __name__=='__main__':main()
