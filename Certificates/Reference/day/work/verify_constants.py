"""Small independent checks on the finite labels, chord grid and pilot cases."""
from domains import *
import whole
from collections import Counter
if __name__=='__main__':
    data=records();A=whole.get_boxes()
    hits=Counter()
    for r in data:
        for i,k in r['marks'].items():hits[k]+=1
    assert set(hits)==set(A) and sum(hits.values())==105
    pilot=json.loads(HERE.joinpath('pilot.json').read_text())
    done={k for k,x in pilot.items() if x['leaves']}
    assert done<=set(A)
    assert 'e23' not in done
    assert len(done)==28
    for i,r in enumerate(data):
        live=set(r['marks'].values())-done
        if not live:continue
        for y in r['marks']:
            assert r['intervals'][y]==(Q('.33'),Q('.65'))
    print('PASS 105 marked occurrences, 79 marked domains, 28 selected for direct comparison.')
    print('Left after the direct comparisons:',len(set(hits)-done),'mark types in',sum(bool(set(x['marks'].values())-done) for x in data),'groups.')
