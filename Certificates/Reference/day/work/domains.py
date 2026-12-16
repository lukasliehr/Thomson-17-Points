"""A single box per extension pattern, with a disjunction for the possible maximum.
All support clipping is integer, including comparisons between different interval tables.
"""
from pathlib import Path
import sys, json, os, math
from fractions import Fraction as Q
import numpy as np
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path[:0]=[str(ROOT/'remaining'),str(ROOT/'bulk'/'screen')]
import cover,price,table
def records():
    obj=cover.jobs()['families']
    ident={}
    sets={}
    for tag in obj:
        for index,r in enumerate(obj[tag]['subboxes']):
            for source in r['sources']:
                k=source['key']
                e=tuple(source['marked_in_original'])
                assert (k,e) not in ident
                ident[k,e]=tag[0]+str(index)
                sets.setdefault(k,[]).append(e)
    assert len(ident)==105 and len(sets)==32
    records={}
    for entry in json.loads((ROOT/'bulk/screen/targets.json').read_text()):
        key=entry['key']; p=entry['permutation']
        if not entry['added']:continue
        g=cover.C|set(map(tuple,entry['added']))
        assert {cover.apply(e,p) for e in g}==cover.adjacency(key)
        marks={}
        for d in sorted(g-cover.C):
            r=cover.pairs.index(d)
            name=ident[key,cover.apply(d,p)]
            assert (name[0]=='e')==(d[0] in cover.mid and d[1] in cover.mid)
            marks[r]=name
        assert len(marks)==len(sets[key]) and len(marks)<=5
        intervals=[]
        for e in cover.pairs:
            lo,hi=cover.bounds(g,e)
            if e in cover.diagonals:hi=min(hi,Q(65,100))
            intervals.append((lo,hi))
        assert all(intervals[k]==(Q(33,100),Q(65,100)) for k in marks)
        records[key]=dict(marks=marks,intervals=intervals,key=key)
    return list(records.values())
def maxend(span,t,steps):
    low=table.chord(span[1]);high=table.chord(span[0])+1
    # chord d at cut j, squared, compared with 2-2*t
    m=0
    for j in range(steps):
        if (low*(steps-j)+high*j)**2<=(2-2*t)*(steps*10**9)**2: m=j+1
    return m
def setup(case,active,steps):
    # All optional pairs have identical chord grids, decreasing in the product.
    opt=tuple(case['marks'])
    use=tuple((p,case['marks'][p][0]) for p in opt if case['marks'][p] in active)
    assert use
    span=(Q(33,100),Q(65,100))
    second,equat,vert,single=[maxend(span,Q(h,1000),steps) for h in (350,380,395,440)]
    def trim(c):
        # A true remaining point has a maximum among the active pairs.
        # weak strictness is deliberate on shared endpoints
        stop=min(int(c[p,1]) for p in opt)
        viable=[]
        for p,cls in use:
            limit=vert if cls=='v' else equat if any(q!=p and c[q,0]<second for q in opt) else single
            if c[p,0]<limit and c[p,0]<=stop:viable.append((p,limit))
        if not viable:return False
        head=min(int(c[p,0]) for p,x in viable)
        for q in opt:
            if c[q,0]<head:c[q,0]=min(head,int(c[q,1])-1)
        if len(viable)==1:
            p,limit=viable[0]
            c[p,1]=min(int(c[p,1]),max(limit if limit<stop else stop,int(c[p,0])+1))
        return True
    return trim
