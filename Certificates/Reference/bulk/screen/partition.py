"""Check the edit classification on every surviving graph and record the domains."""
import json,sys,collections
from pathlib import Path
from price import decode, np,TYPES
N=17
I,J=np.triu_indices(17,1)
E=tuple(zip(I.tolist(),J.tolist()))
D=json.loads(Path('graph.json').read_text())
C=np.array(D['adjacency'],'u1')
assert C.shape==(17,17) and (C==C.T).all() and (C<=1).all() and not C.diagonal().any() and C.sum()==80
def read(name):return Path(name).read_bytes().splitlines()
def verify(R):
    x=R['permutation']
    assert sorted(x)==list(range(17))
    d=R['deficit']
    slots=decode(R['key'].encode()+b'\n',d)[0]
    A=np.zeros_like(C);A[I,J]=slots;A+=A.T
    z=A[np.ix_(x,x)]
    assert R['missing']==[[i,j] for i,j in E if C[i,j] and z[i,j]>=3]
    assert R['added']==[[i,j] for i,j in E if not C[i,j] and z[i,j]<3]
    return [TYPES[z[e]] for e in E]
def run():
    rows=json.loads(Path('tail.json').read_text())
    c=collections.Counter();classes=collections.Counter()
    for d in range(7):
        a,b=[],[]
        for r in rows:
            if r['deficit']!=d: continue
            verify(r)
            m=len(r['missing'])
            assert m<=2
            c[m]+=1
            classes[tuple(map(tuple,r['missing']))]+=1
            a.append(r['key'].encode())
            if m!=0:b.append(r['key'].encode())
        assert a==read(f'tail{d}.g6')
        Path(f'different{d}.g6').write_bytes(b''.join(t+b'\n' for t in b))
    assert len(rows)==sum(c.values())
    print('missing', sorted(c.items()),'patterns',len(classes))
if __name__=='__main__': run()
