"""Small exact frame check for the lower bound on distance outside the i180 box."""
from cover import *
if not __debug__:raise RuntimeError('Assertions required')
rho=Q(141,25)
r=Q(179999,10**6)
cut=Q(302,1000)
def check():
    # Gram of the three coordinate columns of the row-normalized integer table.
    B=[[sum(Q(x[i]*x[j],sum(v*v for v in x)) for x in P)-rho*(i==j)
       for j in range(3)] for i in range(3)]
    for i in range(3):
        assert B[i][i]>0
        for j in range(i+1,3):
            for k in range(i+1,3):
                B[j][k]-=B[i][k]*B[j][i]/B[i][i]
    d=r*r/2
    assert 3*cut*cut/rho<rho and d*(rho-d/2)>cut*cut
    print('PASS. Frame lower bound',rho,'and outside the coordinate box, Gram norm >',cut)
def sides(Y):
    # Directed enclosures of the product of two normalized integer rows.
    def bounds(u,v):
        q=sum(x*y for x,y in zip(u,v))
        w=math.isqrt(sum(x*x for x in u)*sum(x*x for x in v))
        return sorted([Q(q,w),Q(q,w+1)])
    return [bounds(Y[i],Y[j]) for i,j in pairs]
def tests():
    for name in marks:
        y=[list(map(int,l.split())) for l in (HOME/f'{name}.txt').read_text().splitlines()]
        z=[max(abs(a-d),abs(b-c)) for (a,b),(c,d) in zip(sides(P),sides(y),strict=True)]
        assert max(z)<r
        print(name,'trial sup displacement <',Q(math.ceil(1000*max(z)),1000))
if __name__=='__main__':check();tests()
