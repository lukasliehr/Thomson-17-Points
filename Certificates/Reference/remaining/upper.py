"""Price every marked subbox for maximum >= .65. Run from a fresh screen build."""
from trial import *
import trial
if not __debug__: raise RuntimeError('Assertions required')
if __name__=='__main__':
    n=int(sys.argv[1])
    bands=[(650,675),(675,700),(700,734)]
    price.TYPES[:],tasks=jobs(bands)
    assert len(tasks)==237
    import trees
    trial.trees=trees
    trees.heuristic=(3.,18.,.4,0.)
    trees.init(5)
    begin=time.monotonic()
    out=[]
    with mp.get_context('fork').Pool(n) as pool:
        for i,r in enumerate(pool.imap_unordered(runjob,[(name,k,a,160001) for name,k,a in tasks])):
            assert r['leaves']>0 and Q(r['margin'])>0,r
            out.append(r)
            if (i+1)%25==0:print('completed',i+1,'of',len(tasks),'elapsed',round(time.monotonic()-begin,1),flush=True)
    for name in sorted(set(k for k,i,v in tasks)):
        rows=[r for r in out if r['name']==name]
        print('PASS',name,len(rows),'boxes',sum(z['leaves'] for z in rows),'leaves','minimum excess',min(Q(z['margin']) for z in rows))
    print('PASS maximum < 0.65, trees',len(out),'leaves',sum(x['leaves'] for x in out),'elapsed',round(time.monotonic()-begin,1))
