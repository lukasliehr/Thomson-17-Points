"""One-parameter characterization of the stationary point in the 17-point ball."""
import local
from flint import arb as A
from itertools import combinations
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
UP=(15,14,1,8,16)
MID=(6,7,2,3,9)
LOW=(13,12,0,11,10)
assert sorted((*UP,*MID,*LOW,4,5))==list(range(17))
def rings(h):
    x=[None]*17
    x[4]=[A(0),A(0),A(1)]
    x[5]=[A(0),A(0),A(-1)]
    r=(1-h*h).sqrt()
    for ring,z,w,step in [(UP,h,r,0),(MID,A(0),A(1),1),(LOW,-h,r,0)]:
        for j,i in enumerate(ring):
            t=A.pi()*(2*j+step)/5
            x[i]=[w*t.cos(),w*t.sin(),z]
    return x
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def force(h):
    x=rings(h)
    r=(1-h*h).sqrt()
    return sum((y[2]-h*y[0]/r)/(2-2*dot(x[15],y)).sqrt()**3 for j,y in enumerate(x) if j!=15)
def check():
    file=Path(__file__).with_name('reference.txt')
    p=local.normed([[A(int(t)) for t in s.split()] for s in file.read_text().splitlines()])
    scale=10**107
    a=int((dot(p[4],p[15])*scale).floor().unique_fmpz())
    assert force(A(a-1)/scale)<0 and force(A(a+2)/scale)>0
    h=(A(a)+A(0,2))/scale
    x=rings(h)
    assert all(abs(dot(p[i],p[j])-dot(x[i],x[j]))<A('1e-103') for i,j in combinations(range(17),2))
    print('PASS. Height strictly between',a-1,'and',a+2,'in units of 10^-107.',flush=True)
if __name__=='__main__':check()
