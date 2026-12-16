"""Reconstruct the outstanding pair intervals and the two marked families using only integers.
The price of an outstanding box is never inferred here. See README.md for the two tests still needed.
"""
from pathlib import Path
import math, json, itertools, argparse
from fractions import Fraction as Q
from collections import Counter, defaultdict
if not __debug__: raise RuntimeError('Assertions required')
HOME=Path(__file__).resolve().parent
ROOT=HOME.parent
P=[list(map(int,s.split())) for s in (ROOT/'candidate/reference.txt').read_text().splitlines()]
n=17
pairs=list(itertools.combinations(range(n),2))
def pair(i,j):return (min(i,j),max(i,j))
def dot(i,j):return sum(u*v for u,v in zip(P[i],P[j],strict=True))
def beyond(e,t):
    i,j=e
    assert t>0
    return dot(i,j)>0 and dot(i,j)**2>t*t*dot(i,i)*dot(j,j)
a=Q(33,100); b=Q(734,1000); h=Q(37,100)
C={e for e in pairs if beyond(e,a)}
assert len(C)==40 and len(P)==17
assert all(beyond(e,Q(5657,10000)) if e in C else not beyond(e,Q(3091,10000)) for e in pairs)
up=(15,14,1,8,16)
low=(13,12,0,11,10)
mid=(6,7,2,3,9)
faces=[(pair(up[k],low[k]),pair(mid[k-1],mid[k])) for k in range(5)]
diagonals={e for f in faces for e in f}
assert not C&diagonals and len(diagonals)==10
marks={'vertical':(0,1),'equatorial':(2,3)}
def apply(e,p):return pair(p[e[0]],p[e[1]])
def action():
    for step,way,swap in itertools.product(range(5),[-1,1],[0,1]):
        p=list(range(n))
        for ring,sibling in ((up,low),(low,up)):
            for j,i in enumerate(ring):p[i]=(sibling if swap else ring)[(step+way*j)%5]
        for j,i in enumerate(mid):p[i]=mid[(step+way*j-(way<0))%5]
        if swap:p[4],p[5]=p[5],p[4]
        assert sorted(p)==list(range(n)) and {apply(e,p) for e in C}==C
        assert {apply(e,p) for e in diagonals}==diagonals
        yield tuple(p)
group=list(action())
assert len(set(group))==20
def adjacency(key):
    k=key.encode()
    assert len(k)==24 and k[0]==80 and all(63<=x<127 for x in k) and (k[-1]-63)%4==0
    bits=[(x-63)>>r&1 for x in k[1:] for r in range(5,-1,-1)]
    return {e for e,v in zip([(i,j)for j in range(17)for i in range(j)],bits[:136],strict=True) if v}
def common(G,e):
    return [k for k in range(17) if all(pair(k,i) in G for i in e)]
def bounds(G,e):
    cc=common(G,e);m=len(cc)
    if e in G: return (a if m else Q(56,100)),b
    if not m:return Q(-1),Q(-23,100)
    # Cauchy on the sum of all common contacts. Any nonedge among them costs at most a.
    den=m+2*sum(b if f in G else a for f in itertools.combinations(cc,2))
    return 2*(m*a)**2/den-1, Q(1,4) if m==1 else (Q(267,1000) if m>=3 else a)
def tables():
    rows=json.loads((ROOT/'bulk/screen/targets.json').read_text())
    assert len(rows)==len(set(r['key'] for r in rows))==33
    count=0
    events=[]
    seen=set()
    for r in rows:
        X=r['permutation']
        assert sorted(X)==list(range(n))
        E=adjacency(r['key'])
        G={e for e in pairs if apply(e,X) in E}
        assert len(G)==45-r['deficit'] and C<=G<=C|diagonals
        add=G-C
        assert sorted(add)==list(map(tuple,r['added'])) and not r['missing']
        assert all(not set(f)<=G for f in faces)
        unique=min(tuple(sorted(apply(e,p) for e in add)) for p in group)
        assert unique not in seen
        seen.add(unique)
        if not add:count+=1
        for e in sorted(add):
            tags=[(tag,p) for tag,target in marks.items() for p in group if apply(e,p)==target]
            assert len(tags)==4 and len(set(tag for tag,p in tags))==1
            tag=tags[0][0]
            options=[(tuple(sorted(apply(f,p) for f in add)),p) for _,p in tags]
            S,p=min(options)
            # Direction: original graph label X[i] becomes p[i] in the marked graph.
            q=[None]*n
            for i in range(n):q[X[i]]=p[i]
            assert sorted(q)==list(range(n))
            assert {apply(f,q) for f in E}==C|set(S)
            events.append((tag,S,dict(key=r['key'],marked_in_original=apply(e,X),to_marked=q)))
    assert count==1 and len(events)==105
    return events
def bdict(B):return {f'{i},{j}':[str(l),str(u)] for (i,j),(l,u) in zip(pairs,B,strict=True)}
def jobs(ell=h,cap=b):
    assert a<ell<cap<=b
    events=tables()
    groups=defaultdict(list)
    for tag,S,row in events: groups[tag,S].append(row)
    data={'max_lower':str(ell),'max_upper':str(cap),'families':{}}
    for tag,e in marks.items():
        subs=[]; hulls=[]
        stabilizer=[p for p in group if apply(e,p)==e]
        for (k,S),events0 in sorted(groups.items()):
            if k!=tag:continue
            G=C|set(S)
            B=[bounds(G,f) for f in pairs]
            for i,f in enumerate(pairs):
                if f in diagonals:
                    l,u=B[i]
                    B[i]=(max(l,ell) if f==e else l,min(u,cap))
                assert -1<=B[i][0]<=B[i][1]<=b
            for p in stabilizer:
                hulls.append([B[pairs.index(apply(f,p))] for f in pairs])
            subs.append(dict(additions=S,sources=events0,bounds=bdict(B)))
        B=[(min(v[0] for v in column),max(v[1] for v in column)) for column in zip(*hulls,strict=True)]
        assert all(B[pairs.index(f)]==B[pairs.index(apply(f,p))] for p in stabilizer for f in pairs)
        assert B[pairs.index(e)]==(ell,cap)
        opposite=next(x for face in faces if e in face for x in face if x!=e)
        assert B[pairs.index(opposite)][1]<=a
        assert all(B[pairs.index(f)][0]>=a for f in C)
        # 41 compulsory products >= a separate this entire box from every copy of the optimum.
        data['families'][tag]=dict(mark=e,opposite=opposite,stabilizer=stabilizer,
                                 hull=bdict(B),subboxes=subs)
    return data
def write(dest,check):
    data=jobs()
    raw=json.dumps(data,indent=1)+'\n'
    if check:assert dest.read_text()==raw
    else:dest.write_text(raw)
    for name,q in data['families'].items():
        print(name,'mark',q['mark'],'opposite',q['opposite'],'full cases',sum(len(k['sources']) for k in q['subboxes']),
              'after relabelling',len(q['subboxes']),'counts by added edges',sorted(Counter(len(k['additions']) for k in q['subboxes']).items()))
    print('PASS cover of the 33 forwarded graphs, pending the two energy tests for maximum > 37/100')
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--check',action='store_true')
    write(HOME/'boxes.json',p.parse_args().check)
