"""Cross-check every entry of the interval propagation tables by rational endpoints."""
from domains import *
import csv,angletrim
from itertools import product
from bisect import bisect_left
def check():
    src=HERE.parent/'anchored'
    caps=set(tuple(map(int,r[:4])) for r in csv.reader((src/'affine.csv').open()))
    assert {(650,1000,0,-492415),(650,700,700,-862375),(734,840,840,-953965),(734,1125,0,-543602)}<=caps
    T=angletrim.star.table
    assert min(T)>=Q(33,100) and max(T)==Q(734,1000)
    tested=set(); marked=set();starcount=0
    for case in records():
        G=cover.C|{cover.pairs[i] for i in case['marks']}
        for p in case['marks']:
            A=case['intervals'][p]
            yy=angletrim.grid(A)
            for k in (350,380,395,440):
                tok=(A,k)
                if tok in marked:continue
                marked.add(tok)
                assert [j for j in range(32) if yy[j]>=Q(k,1000)]==list(range(maxend(A,Q(k,1000),32)))
        for z,(u,v) in angletrim.star.stars(G):
            starcount+=1
            A,B,C=[case['intervals'][cover.pairs.index(cover.pair(*e))] for e in ((u,z),(v,z),(u,v))]
            key=A,B,C
            if key in tested:continue
            tested.add(key)
            X,Y,Z=angletrim.links(A,B,C)
            for i,j in product(range(32),repeat=2):
                p,q=sorted([min(cover.b,angletrim.grid(span)[r],span[1]) for span,r in [(A,i),(B,j)]])
                H=min(T[k][0] for k in T if k>=p)
                H=min(H,min(T[k][1] for k in T if k>=q))
                H=min(H,T[Q(734,1000)][2])
                H=min(H,Q(84,100)*(p+q)-Q(953965,10**6),Q(1125,1000)*p-Q(543602,10**6))
                if p<=Q(65,100):H=min(H,p-Q(492415,10**6))
                if q<=Q(65,100):H=min(H,Q(7,10)*(p+q)-Q(862375,10**6))
                H=max(H,-1)
                for k,v0 in enumerate(angletrim.grid(C)[1:]):
                    if v0<=H:
                        assert X[32*i+j]<=k
                        assert i<Y[32*j+k] and j<Z[32*i+k]
    print('PASS all chord endpoints,',starcount,'opposite incidences,',len(tested),'different tables')
if __name__=='__main__':check()
