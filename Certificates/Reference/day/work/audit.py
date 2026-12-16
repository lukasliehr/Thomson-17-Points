"""Independent arithmetic checks of the harmonic comparison tables and signed kernel.
Use the diagonal checker's build directory as the working directory.
"""
from domains import Q, cover, price, table, records
from math import comb, isqrt, lcm
import whole, trial, struct, random

def entries(d,depth,pairs):
    # Closed form of P_k(1-r^2/2). Evaluate each elevated Bernstein
    # coefficient by polarization, independently of power shifts and bisection.
    n=2*d+1
    D=10**9*(1<<depth)
    factors=[comb(n,k)*D**k for k in range(n+1)]
    H=lcm(*factors)*4**d
    terms=[[(0,H)]]
    for k in range(1,d+1):
        terms.append([(2*j+1,-2*(-1)**j*comb(k,j)*comb(k+j,j)*(H//(4**j*factors[2*j+1])))
                      for j in range(k+1)])
    for lo,hi in pairs:
        assert -1<=lo<=hi<1
        a=isqrt((2-2*hi)*10**18//1)
        b=isqrt((2-2*lo)*10**18//1)+1
        assert Q(a*a,10**18)<=2-2*hi<=2-2*lo<Q(b*b,10**18)
        for seg in range(1<<depth):
            L=(a<<depth)+(b-a)*seg
            R=L+b-a
            # At row i use i copies of R and n-i copies of L.
            for i in range(n+1):
                e=[1]
                for x in [L]*(n-i)+[R]*i:
                    e.append(0)
                    for j in range(len(e)-1,0,-1):
                        e[j]+=x*e[j-1]
                den=e[1]*(H//factors[1])
                assert den>0
                for coef in terms:
                    yield (sum(e[k]*v for k,v in coef)<<26)//den

def compare(d,depth,bounds):
    a,rows=table.table(d,depth,bounds)
    assert rows==(1<<depth)*(2*d+2)
    for x,y in zip(a,entries(d,depth,bounds),strict=True):
        assert x==y and abs(y)<=1<<28
    print('PASS harmonic tables, degree',d,'segments',1<<depth,'intervals',len(bounds),'entries',len(a))
    return a,rows

def integer_test(bounds,coeff,rows):
    price.TYPES[:]=bounds
    price.kernel.cache_clear()
    check,_,_,rank=price.kernel(5,5,'stable')
    assert list(rank)==[9,3,4,3,2]
    rng=random.Random(486123)
    for rep in range(6):
        columns=[[rng.randint(-4400,4400) for i in range(17)] for _ in range(sum(rank))]
        slots=bytes(rng.randrange(len(bounds)) for e in cover.pairs)
        cuts=[];S=-(sum(a*a for row in columns for a in row)<<26)
        for p,(i,j) in enumerate(cover.pairs):
            k=0;z=[]
            for w in rank:
                z.append(sum(a[i]*a[j] for a in columns[k:k+w]))
                k+=w
            assert sum(map(abs,z))+(1<<30)<(1<<34)
            l,r=sorted(rng.sample(range(33),2)) if rep else (0,32)
            cuts.extend((l,r))
            lo=6*(slots[p]*rows+12*l)
            hi=6*(slots[p]*rows+12*r)
            S+=sum(min(0,u) for u in z)
            S+=min((coeff[h]<<30)+sum(b*coeff[h+j+1] for j,b in enumerate(z)) for h in range(lo,hi,6))
        assert 0<S<1<<76
        packed=struct.pack('<357h',*(a for r in columns for a in r))
        assert check(packed,slots,bytes(cuts))==Q(S//(1<<14),1<<42)
        assert check(packed,slots,bytes([1,1]+cuts[2:]))<0
    print('PASS signed integer kernel against Python integers on six deterministic tests.')

def main():
    initial=list(price.TYPES)
    upper,jobs=trial.jobs([(650,675),(675,700),(700,734)])
    assert len(jobs)==237
    pilot=whole.get_boxes()
    grouped=records()
    all_bounds=sorted(set(initial+upper+[(initial[4][0],Q(1,4))]+
                          [b for case in grouped for b in case['intervals']]+
                          [b for values in pilot.values() for b in values]))
    assert len(all_bounds)<256
    compare(5,4,initial)
    compare(6,4,initial)
    coeff,rows=compare(5,5,all_bounds)
    integer_test(all_bounds,coeff,rows)
if __name__=='__main__':main()
