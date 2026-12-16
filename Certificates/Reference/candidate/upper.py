"""Standalone energy ceiling from normalized integer vectors, standard library only."""
from fractions import Fraction
from itertools import combinations
from math import isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")

def dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))

def check():
    rows=[list(map(int,s.split())) for s in Path(__file__).with_name("reference.txt").read_text().splitlines()]
    assert len(rows)==17 and all(len(r)==3 and dot(r,r)>0 for r in rows)
    scale=10**110
    total=0
    for x,y in combinations(rows,2):
        u=dot(x,y)
        d=isqrt(dot(x,x)*dot(y,y))+int(u<0)
        # u/d bounds the normalized dot product from above for either sign of u.
        assert d>0 and u<d
        total+=isqrt((scale*scale*d)//(2*(d-u)))+1
    assert Fraction(total,scale)<Fraction(106050404829,10**9)
    print(f"PASS. E(P) < {total//scale}.{total%scale:0110d} < 106.050404829")

if __name__=="__main__":
    check()
