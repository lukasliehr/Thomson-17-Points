"""Small read-only status check. Does not verify energy inequalities."""
from pathlib import Path
import json,sqlite3,sys,time,os
from collections import Counter
p=sys.argv[1] if len(sys.argv)>1 else 'jobs.db'
db=sqlite3.connect('file:'+p+'?mode=ro',uri=True,timeout=60)
db.execute('BEGIN')
r={i:[0,0,0,0,0,0] for i, in db.execute('select g from groups')}
t=Counter()
minimum=1.
for i,stats in db.execute('select g,stats from part'):
 if stats is None:r[i][0]+=1;continue
 rec=json.loads(stats)
 for j,x in enumerate(rec['stat'][:3]):r[i][j+1]+=x
 r[i][4]+=rec['cpu'];r[i][5]+=rec.get('geometry',0)
t=[sum(row[k] for row in r.values()) for k in range(6)]
print('finished',sum(not x[0]for x in r.values()),'of',len(r),'graph groups, pending packets',t[0],flush=True)
print('visited',t[1],'energy leaves',t[2],'structural leaves',t[3],'by angle',t[5],'worker CPU hours',round(t[4]/3600,3))
print('nodes / CPU second',round(t[1]/max(.001,t[4]),1))
if '--brief' not in sys.argv:
 print('group pending nodes leaves pruned CPU_sec')
 for j in sorted(r):print('%2d %4d %10d %10d %5d %7.1f'%(j,*r[j][:5]))
