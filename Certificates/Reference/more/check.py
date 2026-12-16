"""Optional sharper covering lemma when the equatorial maximizer is isolated."""
from pathlib import Path
from fractions import Fraction as Q
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/'candidate'),str(ROOT/'remaining')]
import cover,check16
from unpack import unpack
if not __debug__:raise RuntimeError('Assertions required')
check16.use_gmpy2()
def verify(path):
    m=cover.jobs(Q(38,100),Q(44,100))['families']['equatorial']
    z=unpack(path)
    assert z.sizes==[1]*17 and sorted(z.edges)==cover.pairs and len(z.triples)==680
    for i,j in cover.pairs:
        l,u=map(Q,m['hull'][f'{i},{j}'])
        if (i,j) in cover.diagonals and (i,j)!=(2,3):u=min(u,Q(35,100))
        p=z.pair[i,j]
        assert check16.as_fraction(p['lo'])<=l<=u<=check16.as_fraction(p['hi']),(i,j,l,u)
        assert not any(p['extra'])
    n=check16.as_fraction(check16.verify(z)['bound'])
    print('Equatorial [0.38,0.44], second maximum <= 0.35. Bound',check16.dec_floor(n,18),flush=True)
    assert n>Q(106050404829,10**9)
    print('PASS optional second-largest-diagonal comparison')
if __name__=='__main__':verify(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('narrow.xz'))
