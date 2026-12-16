"""Pack by retaining one positive square decomposition per orbit.
The rounded data are verified again after full expansion.
"""
from functools import lru_cache
import sys,json,gzip,lzma
from pathlib import Path
import itertools
from fractions import Fraction as Q
import check16
def move(t,p):
    return tuple(sorted(p[i] for i in t))
@lru_cache(None)
def move_exps(deg,r):
    E=check16.mexps(deg);lookup={e:j for j,e in enumerate(E)}
    return [lookup[tuple(e[k] for k in r)] for e in E]
def expand(data):
    """Expand to an ordinary N16-typed-cert-1 instance. No inference uses symmetry."""
    perms=data['perms']; res={k:v for k,v in data.items() if k!='perms'}
    ez={};tz={};rz={}
    for p in perms:
        for x in data['pairs']:
            i,j=move((x['a'],x['b']),p)
            if (i,j) not in ez:
                ez[i,j]=dict(x,a=i,b=j,shares={str(p[int(z)]):q for z,q in x['shares'].items()})
        for x in data['roots']:
            i=p[x['a']]
            if (i,x['k']) not in rz:
                rz[i,x['k']]=dict(x,a=i,feats=[q if q==['g'] else [p[q[0]],q[1]] for q in x['feats']])
        for x in data['triples']:
            orig=x['t'];t=move(orig,p)
            if t not in tz:
                axes=list(itertools.combinations(t,2))
                r=tuple(axes.index(move(e,p)) for e in itertools.combinations(orig,2))
                blocks=[]
                for b in x['blocks']:
                    w=b['w'];deg=b['deg'];v=b['U']
                    wt=w if w in ('one','det') else w[:2]+str(r[int(w[2])])
                    blocks.append(dict(w=wt,deg=deg,U=dict(v,m=[v['m'][i] for i in move_exps(deg,r)])))
                tz[t]=dict(t=list(t),blocks=blocks)
    res.update(pairs=list(ez.values()),roots=list(rz.values()),triples=list(tz.values()))
    return res
def unpack(path):
    with lzma.open(path,'rt') as f: return check16.Cert(expand(json.load(f)))
