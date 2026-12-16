"""Remaining two-mark cases on the equatorial 0.38 to 0.44 band."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'remaining'))
import cover as c
if not __debug__:raise RuntimeError('Assertions required')
def remaining():
    f=c.jobs(Q(38,100),Q(44,100))['families']['equatorial']
    mark=f['mark']
    earlier=Q(35,100)
    grouped={}
    original=0
    for i,rec in enumerate(f['subboxes']):
        for x in rec['additions']:
            if x==mark:continue
            original+=1
            q,p=min((c.apply(x,p),p) for p in f['stabilizer'])
            assert c.apply(mark,p)==mark
            B={c.apply(e,p):list(map(Q,rec['bounds'][f'{e[0]},{e[1]}'])) for e in c.pairs}
            B[q][0]=max(B[q][0],earlier)
            assert all(l<=r for l,r in B.values())
            grouped.setdefault(q,[]).append((i,x,p,B))
    result=[]
    for q,items in sorted(grouped.items()):
        z=[(min(y[3][e][0] for y in items),max(y[3][e][1] for y in items))for e in c.pairs]
        result.append(dict(second=q,hull=c.bdict(z),sources=[(i,x,p) for i,x,p,_ in items]))
        print('second',q,'source choices',len(items))
    assert sum(len(v['sources']) for v in result)==original
    print('Equatorial patterns',len(f['subboxes']),'with a second diagonal',len({j for a in result for j,x,p in a['sources']}),'two-mark hulls',len(result))
    return dict(first=mark,first_range=['19/50','11/25'],second_range=['7/20','11/25'],cases=result)
if __name__=='__main__':
    data=json.dumps(remaining(),indent=1)+'\n'
    if '--check' in sys.argv:assert (D/'pairs.json').read_text()==data
    else:(D/'pairs.json').write_text(data)
