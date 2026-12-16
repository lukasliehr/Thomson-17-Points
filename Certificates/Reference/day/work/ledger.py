"""Produce a human-readable ledger. The two replay programs check the actual trees."""
from pathlib import Path
from fractions import Fraction as Q
import json,sys
if not __debug__: raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
def read(p):return json.loads(p.read_bytes())
def main(path):
    pilot={k:v for k,v in read(HERE/'pilot.json').items() if v['leaves']}
    p=sum(r['leaves'] for r in pilot.values())
    plow=min(Q(r['margin']) for r in pilot.values())
    assert len(pilot)==28 and p==488945 and plow>0
    lines=[]
    add=lines.append
    add('# Finite ledger for the diagonal comparison\n')
    add('All margins in this file are measured against the exact rational ceiling $U=106.050404829$. The table is generated from the proof files. The [full replay](../REPLAY-FULL.md) checks the inequalities and proves coverage.\n')
    add('The [28 direct marked trees](work/pilot.json) have **'+f'{p:,}'+'** energy leaves. Their least margin is $'+str(plow)+'$. Records with zero leaves provide no exclusions.\n')
    add('The remaining 51 marked domains are covered by 21 full graph trees. The identifiers count nonempty additions in the order of the [graph list](../bulk/screen/targets.json), starting with zero. Each row links to the data needed to regenerate one tree. The pruning column counts boxes with no compatible maximum or a geometric contradiction. The depth of the full root is zero.\n')
    add('| Graph | Remaining marks | Nodes | Energy leaves | Pruned | Max depth | Least margin over $U$ |')
    add('|---|---|---:|---:|---:|---:|---:|')
    tally=[0]*4
    files=sorted(path.glob('g*.json'))
    assert len(files)==21
    seen=set();low=Q(1);height=0;fragments=0;initial=0
    for f in files:
        r=read(f);num=int(f.stem[1:])
        assert r['pending']==0 and r['angles']==1 and r['parts'][0][0]==''
        marks=set(r['spec']['active'])
        assert not marks.intersection(pilot) and not marks.intersection(seen)
        seen.update(marks)
        n,l,u,g=r['tally']
        assert 2*(l+u)==n+1 and 0<=g<=u
        v=Q(r['low'])
        assert min(Q(x[5]) for k,x in r['parts'])==v>0
        low=min(low,v)
        h=max(x[3] for k,x in r['parts'])
        for j in range(4):tally[j]+=r['tally'][j]
        height=max(height,h);fragments+=len(r['parts']);initial+=r['initial']
        names=', '.join(sorted(marks))
        add(f'| [{num}](work/complete/{f.name}) | {names} | {n:,} | {l:,} | {u:,} | {h} | {float(v):.5e} |')
    assert set(pilot)|seen=={f'{k}{j}' for k,h in [('v',36),('e',43)] for j in range(h)}
    n,l,u,g=tally
    assert n+21==2*(l+u) and len(seen)==51
    add(f'| **Total** | **{len(seen)}** | **{n:,}** | **{l:,}** | **{u:,}** | **{height}** | **{float(low):.5e}** |\n')
    add('The exact least energy margin in these 21 trees is $'+str(low)+f'$. Decimal entries in the table are for orientation. Of the pruned leaves, {u-g:,} use the possible maxima and {g:,} use angular impossibility. The angular bounds can also contract an interval before its energy check.\n')
    add(f'The verifier expands {fragments:,} fragments with no pending subtree. The initial fragments use the maximum implications alone on {initial:,} nodes. Subsequent fragments include the angular propagation. The full binary tree identity is {n:,} + 21 = 2 × ({l:,} + {u:,}).\n')
    add(f'The two middle-band passes use **{p+l:,}** energy leaves in total. With the earlier 600,679 graph subdivision leaves and 390,658 upper-band leaves this gives **{p+l+600679+390658:,}** successful energy leaves in these four stages. This number excludes single-box graph tests, polynomial subdivisions within separate stationary inequalities and internal nodes. No computational timing enters an acceptance test.\n')
    return '\n'.join(lines)
if __name__=='__main__':
    data=main(HERE/'complete')
    if '--check' in sys.argv:
        assert data==(HERE.parent/'RESULTS.md').read_text()
        print('PASS summary for 28 direct and 21 grouped trees')
    else:print(data,end='')
