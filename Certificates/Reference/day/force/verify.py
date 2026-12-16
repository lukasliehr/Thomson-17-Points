"""Exact replay of a labelled interval inequality with directed force projections."""
import os,sys,json,itertools
from fractions import Fraction as R
from pathlib import Path
from functools import lru_cache
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
ROOT=Path(os.environ.get('N17_ROOT',HERE.parents[1]))
sys.path[:0]=[str(ROOT/p) for p in ['candidate','remaining','candidate/gaps']]
import check16 as ck,unpack,cover as cv,distance
import univariate as un
sys.path.insert(0,str(HERE.parent/'anchored'))
import star
ck.use_gmpy2()
Q=ck.Q
D=2**52
a,b=Q(33,100),Q(367,500)
U=Q(106050404829,10**9)
tiny=Q(1,10**13)
def edge(i,j):return (min(i,j),max(i,j))
def key(e,d,mode):return ','.join(map(str,(*e,d,mode)))

@lru_cache(None)
def fit_check(lo,hi,s0,s1,center,mode,r,err):
    assert -1<=lo<hi<=b and mode in ('p','f','d') and all(type(y) is int for y in r) and type(err) is int and err>=0
    m=(lo+hi)/2;rad=(hi-lo)/2
    P=ck.ucheb_to_mono([Q(x,D) for x in r]);beta=Q(err,D)
    t=[Q(1),Q(0),Q(-1,2)]
    x=[(1-m)/rad,Q(0),Q(-1,2)/rad]
    lhs=ck.ucompose(P,x)
    rhs=[Q(1)] if mode!='d' else [Q(1),0,Q(-1,4)]
    chord=[0,0,0,1] if mode=='p' else [0,1]
    diff=ck.uadd(ck.umul(lhs,chord),rhs,-1)
    g=[1-center,0,Q(-1,2)]
    env=ck.umul(chord,ck.uadd([tiny],ck.umul(g,g),beta))
    for sign in (-1,1):
        poly=ck.uadd(env,diff,sign)
        ok=un.prove_nonneg(list(map(ck.as_fraction,poly)),ck.as_fraction(s0),ck.as_fraction(s1),False)
        assert ok[0],(lo,hi,center,mode,err,ok)
    return P,beta

def verify(name,cap):
    ct=unpack.unpack(Path(name+'.xz'))
    assert ct.sizes==[1]*17 and ct.edges==cv.pairs and len(ct.triples)==680
    # Verify the union directly at 0.33. No assumption on which diagonal is the largest.
    assert cap==400
    cases=json.loads((ROOT/'bulk/screen/targets.json').read_text())
    assert len(cases)==33
    for case in cases:
        X=case['permutation']
        assert sorted(X)==list(range(17))
        E=cv.adjacency(case['key'])
        G={e for e in cv.pairs if cv.apply(e,X) in E}
        assert cv.C<=G<=cv.C|cv.diagonals
        B={}
        for e in cv.pairs:
            lo,hi=cv.bounds(G,e)
            if e in cv.diagonals:hi=min(hi,R(cap,1000))
            B[star.label(e)]=(lo,hi)
        B=star.tighten(G-cv.C,B)
        for e,(l,u) in B.items():
            row=ct.pair[e]
            assert ck.as_fraction(row['lo'])<=l<=u<=ck.as_fraction(row['hi']),(e,l,u)
    print('PASS 33 unmarked domains with ten diagonals at most .40, including the candidate')
    data=json.loads(Path(name+'.force').read_text())
    t0={e:Q(x) for e,x in zip(ct.edges,data['centers'],strict=True)}
    for e,(l,h) in zip(ct.edges,distance.sides(cv.P),strict=True):
        t=ck.as_fraction(t0[e])
        assert t-R(1,10**9)<l<=h<t+R(1,10**9)
    distance.check()
    @lru_cache(None)
    def fit(e,d,mode):
        r,err=data['table'][key(e,d,mode)]
        p=ct.pair[e]
        return fit_check(p['lo'],p['hi'],p['s0'],p['s1'],t0[e],mode,tuple(r),err)
    pair_extra={e:[] for e in ct.edges};tri_extra={t:{} for t in ct.triples}
    errors={e:Q(0) for e in ct.edges};total=Q(0)
    for i,j,d,w in data['weights']:
        assert all(type(u) is int for u in (i,j,d,w))
        assert 0<=i<17 and 0<=j<17 and i!=j and d in (0,1) and type(w) is int
        lam=Q(w,D)
        e=edge(i,j);p=ct.pair[e]
        s=[p['mid'],p['rad']]
        M=[lam] if d==0 else [lam*(p['mid']-t0[e]),lam*p['rad']]
        W=sum(map(abs,M));sm=sum(map(abs,s))
        diag,ed=fit(e,d,'d')
        pair_extra[e]=ck.uadd(pair_extra[e],ck.umul(M,diag))
        errors[e]+=W*ed;total+=W*tiny
        for k in range(17):
            if k in e:continue
            u=edge(i,k);v=edge(j,k)
            t=tuple(sorted((i,j,k)));axes=list(itertools.combinations(t,2))
            ia,ib,ic=map(axes.index,(u,v,e))
            A=ck.axis_poly(M,ic);S=ck.axis_poly(s,ic);V=ck.linear(ct.pair[v],ib)
            P,ep=fit(u,d,'p');F,ef=fit(u,d,'f')
            Y=ck.pmul(ck.padd(V,S,-1),ck.axis_poly(P,ia))
            ck.padd(Y,ck.pmul(S,ck.axis_poly(F,ia)),Q(1,2))
            ck.padd(tri_extra[t],ck.pmul(A,Y))
            diff=abs(ct.pair[v]['mid']-p['mid'])+ct.pair[v]['rad']+p['rad']
            errors[u]+=W*(ep*diff+ef*sm/2)
            total+=tiny*W*(diff+sm/2)
    print('radial checks',fit_check.cache_info(),'uniform loss',float(total),'maximum weighted error',float(max(errors.values())),flush=True)
    # Replace the printed extra potential by its exact quadratic around the registered center.
    c,cent=ck.penalty_form(ct)
    for e,v in cent.items():
        total+=(2+abs(t0[e])+abs(v))*c*abs(t0[e]-v)
    for e,token in zip(ct.edges,data['beta'],strict=True):
        assert type(token) is int and token>=0
        charge=Q(token,D);p=ct.pair[e]
        q=[p['mid']-t0[e],p['rad']]
        pair_extra[e]=ck.uadd(pair_extra[e],ck.umul(q,q),-charge)
        errors[e]-=charge
    remain=c-max(errors.values())
    print('minimum remaining penalty',float(remain),flush=True)
    assert remain>=0
    pair0=ck.pair_poly;tri0=ck.triple_poly
    ck.pair_poly=lambda x,i,j:ck.uadd(pair0(x,i,j),pair_extra[i,j],-1)
    ck.triple_poly=lambda x,t:ck.padd(tri0(x,t),tri_extra[t])
    try:B=ck.verify(ct)['bound']
    finally:ck.pair_poly=pair0;ck.triple_poly=tri0
    assert (distance.cut-12*R(1,10**9))**2>R(91,1000)
    W=B-total+remain*Q(91,1000)
    print('base',ck.dec_floor(B,18),'stationary bound',ck.dec_floor(W,18),'margin',float(W-U),flush=True)
    assert W>U
    print('PASS at stationary points outside i180 with maximum diagonal at most .40')
if __name__=='__main__':verify(sys.argv[1] if len(sys.argv)>1 else str(HERE/'aim'),400)
