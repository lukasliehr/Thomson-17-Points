"""Exact stationary count test for Thomson 17 at contact threshold 33/100.

Assume the ceiling 106.050404829, stationarity, the pair-product cap .734,
and the established short-arc drawing and empty-triangle theorem at .33.
No connectedness, degree or face count assumption is used as input.
"""
from pathlib import Path
import csv,sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'counts'))
from verify import Face,Q
from check_degree import Valence
if not __debug__: raise RuntimeError('Assertions required')
exe=Path(sys.argv[1]).resolve()
coarse='--coarse' in sys.argv[2:]
short='--short' in sys.argv[2:]
assert set(sys.argv[2:])<={'--short','--coarse'}

# A vertex with at most three contacts at .33 has at most three at .35.
for filename,d in [('valence/N17d3.json',3),('degree7.json',7)]:
    f=Valence(ROOT/filename)
    assert (f.n,f.d,f.eq)==(17,d,0)
    f.prove(exe)

# Every component has minimum degree four. Euler separately in the c
# components gives H >= 8(c-1). Every edge is in at most two triangles,
# giving H <= 60-4m/3. Use a still larger interval. V=n4, n6=2m-85+n4.
opts=[(m,h,d) for m in range(34,46) for h in range(61) for d in range(18)
      if 0<=2*m-85+d<=17-d]
all_opts=list(opts)
caps={39:8,40:7,41:7,42:6,43:6,44:5,45:4}
if coarse: caps={m:8 for m in caps}
def claimed(m,h,d):
    return h==0 and m in caps and d<=caps[m]

# Pre-allowances in units 10^-9 by number of edges in a triple.
# All of these, plus the actual Bernstein subdivision losses, are deducted.
checks=[('trialH',[3900,750,5500,250]),('trialm',[2400]*4),
        ('trialv',[3500]*4),('v43',[900,450,900,450]),('ps40',[400]*4)]
if coarse: checks=checks[:3]
if short:
    # V >= 85-2m. With H=0 the degree-four cuts alone imply m>=39.
    skip={'trialm'} if coarse else {'trialm','trialv'}
    checks=[row for row in checks if row[0] not in skip]
margins=[]
for name,allowances in checks:
    print(name,'allowances',allowances,'* 10^-9',flush=True)
    f=Face(ROOT/'counts'/(name+'.json'))
    assert f.n==17 and f.dmax==6
    assert f.box==[(Q(-1),Q(33,100)),(Q(33,100),Q(734,1000))]
    p,q,r,s=f.checked(exe,[Q(k,10**9) for k in allowances],weighted=True)
    if name in ('trialH','trialm','trialv'):
        # Check each first-stage conclusion independently from the other two.
        acceptable=[(m,h,d) for m,h,d in all_opts if p*m+q*h+r*d>=s]
        assert all({'trialH': h==0, 'trialm': m>=39, 'trialv': d<=8}[name]
                   for m,h,d in acceptable)
        print('PASS independent bound',name)
    losses=[s-p*m-q*h-r*d for m,h,d in opts]
    removed=[x for x in losses if x>0]
    if removed:
        margin=min(removed)
        margins.append(margin)
        print('minimum excluded margin in units of 10^-9',
              int(margin*10**9))
    opts=[o for o,delta in zip(opts,losses) if delta<=0]
    print('surviving parameter triples',len(opts))
assert (40,0,5) in opts
assert all(claimed(*o) for o in opts)
print('PASS H=0, m>=39, V obeys the printed table')
for m in caps:
    ds=[d for e,h,d in opts if e==m]
    print('m',m,'admitted n4',ds)
print('minimum excluded margin in units of 10^-9',int(min(margins)*10**9))

# This is a count on tabulated plantri output, separate from the inequalities.
with (ROOT/'geometry'/'pentagon17.csv').open() as src:
    rows=list(csv.DictReader(src))
from_log={}
for line in (ROOT/'geometry'/'full17.log').read_text().splitlines():
    fields=line.split()
    if len(fields)==4 and all(s.isdigit() for s in fields):
        k,h,d,n=map(int,fields)
        assert (k,h,d) not in from_log
        from_log[k,h,d]=n
assert len(from_log)==len(rows)
sums={m:0 for m in caps}
base={m:0 for m in caps}
for row in rows:
    m=45-int(row['deficit'])
    h,d=int(row['H']),int(row['n4'])
    assert from_log.pop((45-m,h,d))==int(row['total'])
    if h==0 and m in base and d<=8:
        base[m]+=int(row['total'])
    if claimed(m,h,d):
        sums[m]+=int(row['total'])
assert not from_log
print('plantri counts before the last two inequalities',base)
print('plantri total before the last two inequalities',sum(base.values()))
assert sum(base.values())==10883461
print('plantri counts by edges',sums)
print('plantri total',sum(sums.values()))
assert sum(sums.values())==(10883461 if coarse else 6302067)
