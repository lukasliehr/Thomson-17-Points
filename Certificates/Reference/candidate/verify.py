"""Check the exact 17-point local argument and each penalized bridge."""
from fractions import Fraction as Q
import itertools,sys
from pathlib import Path
import local,check16,rings
from unpack import unpack
if not __debug__:raise RuntimeError('Assertions required')
check16.use_gmpy2()
D=Path(__file__).resolve().parent
pairs=list(itertools.combinations(range(17),2))
P=[list(map(int,s.split())) for s in (D/'reference.txt').read_text().splitlines()]
assert len(P)==17 and all(len(row)==3 for row in P)
def dot(i,j):return sum(u*v for u,v in zip(P[i],P[j]))
def compare(i,j,t):
    # Sign of p_i.p_j - t with unit p_i's.
    u=dot(i,j)
    if t<0<=u:return 1
    if u<0<=t:return -1
    x=u*u-t*t*dot(i,i)*dot(j,j)
    return (1 if u>=0 else -1)*(int(x>0)-int(x<0))
U=Q(106050404829,10**9)
a=Q(33,100); b=Q(734,1000)
A=[[int(i!=j and compare(i,j,a)>0) for i in range(17)] for j in range(17)]
assert sum(map(sum,A))==80
assert all(compare(i,j,Q(5657,10000))>0 if A[i][j] else compare(i,j,Q(3091,10000))<0 for i,j in pairs)
def pair(i,j):
    return tuple(sorted((i,j)))
faces=[(pair(rings.UP[k],rings.LOW[k]),pair(rings.MID[k],rings.MID[k-1])) for k in range(5)]
diagonals={e for face in faces for e in face}
assert len(diagonals)==10
for ((i,j),(u,v)) in faces:
    assert not A[i][j] and not A[u][v] and A[i][u] and A[i][v] and A[j][u] and A[j][v]
    assert {k for k in range(17) if A[u][k] and A[v][k]}=={i,j}
assert sum(A[i][j]*A[j][k]*A[k][i] for i,j,k in itertools.combinations(range(17),3))==20
for ring,pole in [(rings.UP,4),(rings.LOW,5)]:
    for k,i in enumerate(ring):
        assert {j for j in range(17) if A[i][j]}=={pole,ring[k-1],ring[(k+1)%5],rings.MID[k],rings.MID[k-1]}
augmented=[[int(A[i][j] or pair(i,j) in diagonals) for j in range(17)] for i in range(17)]
def graph_box(i,j,cap=None):
    if A[i][j]:return a,b
    m=sum(x*y for x,y in zip(A[i],A[j]))
    if m==0:
        if cap is None:return Q(-1),Q(-14,100)
        if not any(x*y for x,y in zip(augmented[i],augmented[j])):
            return Q(-1),Q(-23,100)
        return Q(-1),{35:Q(-10,100),37:Q(-4,100)}[cap]
    h=Q(cap,100) if cap and (i,j) in diagonals else a
    return 2*m*a*a/(1+(m-1)*b)-1,h
def check(which,rad=None):
    ct=unpack(D/(which+'.xz'))
    assert ct.sizes==[1]*17 and sorted(ct.edges)==pairs and len(ct.triples)==680
    c,t=check16.penalty_form(ct)
    c=check16.as_fraction(c)
    assert c>0
    err=Q(1,10**9)
    for i,j in pairs:
        tau=check16.as_fraction(t[i,j])
        assert compare(i,j,tau+err)<0 and compare(i,j,tau-err)>0
        if rad is None:l,h=graph_box(i,j,{'high35':35,'high37':37}.get(which))
        else:
            l=max(Q(-1),tau-rad-err)
            h=min(b,tau+rad+err)
        entry=ct.pair[i,j]
        assert check16.as_fraction(entry['lo'])<=l<=h<=check16.as_fraction(entry['hi']),(i,j,l,h)
    B=check16.as_fraction(check16.verify(ct)['bound'])
    print(which,'penalty',c,'lower',check16.dec_floor(B,18),'loss',check16.dec_ceil(U-B,18),flush=True)
    r={'whole':Q(118,10000),'i180':Q(9,1000),'high35':Q(1,50),'high37':Q(1,50)}[which]
    z=r-12*err
    assert 0<z<r<Q(539,10000)
    assert B>U-c*z*z
    print(which,'PASS. Gram radius below',r)
if __name__=='__main__':
    msg=local.check(D,17)
    rings.check()
    assert 'Gram_radius=539/10000' in msg
    floor=Q(msg.split('E_floor_100=')[1].split()[0])
    assert floor+Q(1,10**100)<U
    for name in sys.argv[1:] or ['whole','i180']:
        check(name,Q(179999,10**6) if name=='i180' else None)
