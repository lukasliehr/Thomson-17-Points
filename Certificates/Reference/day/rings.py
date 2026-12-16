"""Small independent check of the one-parameter solution using only integer square roots.
The global step is separate. See RINGS.md for the strict convexity argument.
"""
from pathlib import Path
from math import isqrt
from fractions import Fraction as Q
from itertools import combinations
if not __debug__: raise RuntimeError('Assertions required')
S=10**140
class Box:
    def __init__(self,l,h=None):
        self.l=Q(l);self.h=Q(l if h is None else h);assert self.l<=self.h
    def __add__(self,x):
        if not isinstance(x,Box):x=Box(x)
        return Box(self.l+x.l,self.h+x.h)
    __radd__=__add__
    def __neg__(self):return Box(-self.h,-self.l)
    def __sub__(self,x):return self+-x
    def __rsub__(self,x):return x+-self
    def __mul__(self,x):
        if not isinstance(x,Box):x=Box(x)
        t=(self.l*x.l,self.l*x.h,self.h*x.l,self.h*x.h)
        return Box(min(t),max(t))
    __rmul__=__mul__
    def inv(self):
        assert self.l>0
        return Box(1/self.h,1/self.l)
    def sqrt(self):
        assert self.l>0
        a=isqrt(int(self.l*S*S));b=isqrt(int(self.h*S*S))+1
        assert Q(a*a,S*S)<=self.l<=self.h<=Q(b*b,S*S)
        return Box(Q(a,S),Q(b,S))
def orbit(h):
    # Return the 136 products and their h derivatives in the old numbering.
    a=(Box(5).sqrt()-1)*Q(1,4);b=(-Box(5).sqrt()-1)*Q(1,4)
    cos=(Box(1),-b,a,-a,b,Box(-1),b,-a,a,-b)
    z=Box(0);one=Box(1)
    r=(1-h*h).sqrt();rp=-h*r.inv()
    X={4:(one,z,z,z,0),5:(-one,z,z,z,0)}
    for labels,ht,slope,rad,dr,shift in (
        ((15,14,1,8,16),h,one,r,rp,0),((13,12,0,11,10),-h,-one,r,rp,0),
        ((6,7,2,3,9),z,z,one,z,1)):
        for j,i in enumerate(labels):X[i]=(ht,slope,rad,dr,2*j+shift)
    assert sorted(X)==list(range(17))
    for i,j in combinations(range(17),2):
        u,up,x,xp,k=X[i];v,vp,y,yp,l=X[j];c=cos[(k-l)%10]
        yield i,j,u*v+c*x*y,up*v+u*vp+c*(xp*y+x*yp)
def calc(h):
    E=Box(0);d=Box(0)
    for i,j,t,dt in orbit(h):
        f=(2-2*t).sqrt().inv()
        E+=f;d+=dt*f*f*f
    return E,d
def run():
    # The endpoints are proposed decimals. Acceptance needs the two signs.
    u=60955759905548077721143918615883496112699926270501562746609554350976018193881775604959487283830663489325383
    a,b=Q(u,10**107),Q(u+3,10**107)
    assert 0<a<b<1
    assert calc(Box(a))[1].h<0<calc(Box(b))[1].l
    h=Box(a,b);E,_=calc(h)
    m=int(E.l*10**100)
    assert m<Q(10**100)*E.l<=Q(10**100)*E.h<m+1
    assert E.h<Q('106.050404829')
    dots=[list(map(int,t.split())) for t in (Path(__file__).resolve().parents[1]/'candidate/reference.txt').read_text().splitlines()]
    def dot(i,j):return sum(u*v for u,v in zip(dots[i],dots[j],strict=True))
    for i,j,t,_ in orbit(h):
        q=Box(dot(i,j))*Box(dot(i,i)*dot(j,j)).sqrt().inv()
        delta=t-q
        assert max(-delta.l,delta.h)<Q(1,10**103)
    print('PASS. Height strictly between',u,'and',u+3,'in units of 10^-107')
    print('PASS. E is strictly between the displayed value and that value plus 10^-100')
    print(f'{m//10**100}.{m%10**100:0100d}')
    print('PASS. Every product agrees with the normalized reference to within 10^-103.')
if __name__=='__main__':run()
