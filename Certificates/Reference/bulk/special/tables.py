"""Recompute the signed integer inequalities, never trusting a log."""
from pathlib import Path
import math,sys,json
from verify_hist import Histogram,Q,rational
if not __debug__: raise RuntimeError('Assertions required')
exe=Path(sys.argv[1]).resolve()
with Path(sys.argv[2]).open('w') as f:
 for arg in sys.argv[3:]:
  path=Path(arg)
  a=Histogram(path)
  assert a.box==[(Q(-1),Q(33,100)),(Q(33,100),Q(367,500))]
  assert a.gap[0]>=-Q(14,100) and a.gap[1]<=Q(55,100)
  assert not a.typed and len(a.table)==70
  scale=2**49
  # The rounded base is strictly less than the certified base.
  base=math.ceil(rational(a.check(exe))*scale)-1
  entries=[math.floor(rational(x)*scale) for x in a.table]
  assert abs(base)+136*max(map(abs,entries))<2**62
  print(base,*entries,file=f,flush=True)
  print('verified',path,flush=True)
