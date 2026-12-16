"""Exact check for one common neighbor on the 0.33 map. See README.md."""
from fractions import Fraction as Q
from itertools import product

if not __debug__: raise RuntimeError('Assertions required')
a=Q(33,100)
b=Q(734,1000)
# L is cos^2 of a common lower bound for all angles in any vertex link.
L=b*b*(1-a)**2/((1-a*a)*(1-b*b))
assert all((b-x*y)**2<=L*(1-x*x)*(1-y*y) for x,y in product((a,b), repeat=2))
assert L<(1+2*a)/(2+2*a)  # also used by the 3-connectivity proof
def below(p,P,Qmax,T):
    # p <= p_true <= P, p_true <= q_true <= Qmax
    if Qmax<p: return True
    D=a*a*(1-p)/((1+p)*(1-a*a))
    assert 0<D and D+L<1
    # t <= P Qmax + sqrt(X) - sqrt(Y), where Y>X.
    u=(1-P*P)*(1-Qmax*Qmax)
    X=u*D*L
    Y=u*(1-D)*(1-L)
    d=P*Qmax-T
    if d<=0: return True
    R=Y-X-d*d
    return R>0 and R*R>4*X*d*d

# t>=T implies min(p_true,q_true)>=r and p_true+q_true>=s.
ROWS=((0,379,1113),(25,415,1149),(50,449,1183),(75,482,1216),(100,514,1248),
      (125,545,1279),(150,576,1310),(175,605,1339),(200,634,1368),(225,661,1395),
      (250,688,1422),(275,714,1448),(290,729,1463),
      (51,450,0),(89,500,0),(129,550,0),(145,570,0),(171,600,0),(197,630,0),
      (206,640,0),(215,650,0),(224,660,0),(233,670,0),(242,680,0),(252,690,0),
      (261,700,0),(271,710,0),(281,720,0),(291,730,0),(295,735,0))
def verify(T,r,s):
    for k in range(3300,7340):
        p,P=Q(k,10000),Q(k+1,10000)
        if p>=r and 2*p>=s: break
        qmax=b if p<r else min(b,s-p)
        assert below(p,P,qmax,T),(T,p,qmax)
if __name__=='__main__':
    print("All entries in units of 0.001, assuming t >= T.")
    print("T   min(p,q) lower   p+q lower")
    for row in sorted(ROWS):
        verify(*(Q(i,1000) for i in row))
        print(*row)
    print("PASS t < 0.295 as 0.735 > b.")
    u=(1+Q(267,1000))/2
    assert (u-a*a)/(u+1-2*a)>b*b
    assert 4*a*a/(1+a)-1>Q(-673,1000)
    print("PASS bounds for >=3 common neighbors and for two nonadjacent common neighbors.")
