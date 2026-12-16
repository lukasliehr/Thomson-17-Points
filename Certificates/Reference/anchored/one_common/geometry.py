"""Exact angle bounds under the incidence assumptions in README.md."""
from fractions import Fraction as Q
from itertools import product

if not __debug__: raise RuntimeError('Assertions required')
a=Q(33,100)
b=Q(734,1000)
L=b*b*(1-a)**2/((1-a*a)*(1-b*b))
assert all((b-x*y)**2<=L*(1-x*x)*(1-y*y) for x,y in product((a,b), repeat=2))
assert L<(1+2*a)/(2+2*a)

def below(p,P,q,T):
    # For p <= p_true <= P, q >= p, bound t from above by
    # P q + sqrt(X) - sqrt(Y). This expression increases with q.
    D=a*a*(1-p)/((1+p)*(1-a*a))
    assert 0<D and D+L<1
    u=(1-P*P)*(1-q*q)
    X=u*D*L
    Y=u*(1-D)*(1-L)
    d=P*q-T
    if d<=0: return True
    R=Y-X-d*d
    return R>0 and R*R>4*X*d*d

def check():
    for i in range(3300,7340):
        p,P=Q(i,10000),Q(i+1,10000)
        assert below(p,P,b,Q(295,1000))
        if below(p,P,b,Q(1,4)):
            continue
        # The upper bound minus q is convex in q. Check both endpoints.
        for q in (p,b):
            assert below(p,P,q,p+q-Q(1172,1000))
    print('PASS t<0.295, and t>=0.25 implies p+q>t+1.172.')

if __name__=='__main__': check()
