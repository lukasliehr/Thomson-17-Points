"""The numerical optimizer supplies a candidate and the separate fixed point kernel accepts it.
A node is either pruned by an interval implication, passed by a strict price or split in two.
"""
from domains import *
import run,trees,hashlib,time,ctypes as ct
from functools import lru_cache

def prepare(angles=True):
    global allcases,done
    allcases=run.ledger=records()
    done=run.done={k for k,v in json.loads(HERE.joinpath('pilot.json').read_text()).items() if v['leaves']}
    run.libraries()
    if angles:
        import angletrim
        for r in allcases:
            r['angle']=angletrim.setup_angles(r)

def active_ids():
    return [i for i,r in enumerate(allcases) if set(r['marks'].values())-done]

def spec(idx):
    r=allcases[idx]
    return dict(key=r['key'],active=sorted(set(r['marks'].values())-done))
def initbox():
    return np.tile(np.array([0,32],dtype='u1'),(136,1))

class Solver:
    def __init__(self,id):
        rec=allcases[id]
        self.trim=setup(rec,set(spec(id)['active']),32)
        self.angle=rec.get('angle')
        self.base=trees.base[rec['ids']]
        self.slots=rec['ids'].tobytes()
        self.gap=(self.base[:,1]-self.base[:,0])/32
        self.grid=np.empty_like(self.base)
        self.w=np.ones(136)
    def candidate(self,c,V):
        g=self.grid
        g[:,0]=1-.5*(self.base[:,0]+self.gap*c[:,1])**2
        g[:,1]=1-.5*(self.base[:,0]+self.gap*c[:,0])**2
        if V is None:
            v=np.empty((21,17))
            raw=trees.fast(g.ctypes.data,v.ctypes.data,130,220,250,.025,3)
        else:
            v=V.copy()
            raw=trees.fast(g.ctypes.data,v.ctypes.data,6,42,58,.025,0)
        return raw,v
    def polish(self,v):
        return run.polish(self.grid.ctypes.data,v.ctypes.data,0,8,36,.025,0)
    def price(self,v,c):
        q=np.rint(v*32768)
        if np.all(q<32768) and np.all(q>=-32768):
            buf=q.astype('<i2').tobytes()
            z=trees.check(buf,self.slots,c.tobytes())-price.U
            if z>0:return z,buf
        return None
    def split(self,v,c):
        z=trees.split(self.grid.ctypes.data,v.ctypes.data,c.ctypes.data,self.base.ctypes.data,self.w.ctypes.data,3.,18.,.4,0.,32)
        if z<0:return None
        i,j=z%256,(z>>8)%256
        assert i<136 and c[i,0]<j<c[i,1]
        return i,j,z>=65536
@lru_cache(None)
def solver(id):
    return Solver(id)

def process(id,stack,limit,angles):
    tm=time.process_time();wall=time.monotonic()
    size=len(stack)
    m=solver(id)
    nodes=leaves=skip=level=polished=geometry=0
    worst=Q(1)
    hf=hashlib.sha256()
    trace=bytearray()
    while stack and nodes<limit:
        cuts,V,depth=stack.pop()
        nodes+=1
        level=max(level,depth)
        if not m.trim(cuts):
            trace.append(253);skip+=1;continue
        if angles and not m.angle(cuts):
            trace.append(252);skip+=1;geometry+=1;continue
        raw,v=m.candidate(cuts,V)
        bound=m.price(v,cuts) if raw>0 else None
        refined=False
        if not bound and raw>=-.0005:
            raw=m.polish(v);polished+=1;refined=True
            if raw>0:bound=m.price(v,cuts)
        if bound:
            margin,buf=bound
            leaves+=1;hf.update(buf)
            worst=min(worst,margin)
            trace.append(254 if refined else 255)
            continue
        decision=m.split(v,cuts)
        if not decision:
            return dict(error='no split',nodes=nodes,depth=depth,raw=raw),b'',[(cuts,V,depth)]
        i,j,left=decision
        trace.extend([i,j|(int(refined)<<6)|(int(left)<<7)])
        for k in ([1,0] if left else [0,1]):
            sub=cuts.copy();sub[i,k]=j;stack.append((sub,v,depth+1))
    assert 2*(leaves+skip)+len(stack)==nodes+size and len(trace)==2*nodes-leaves-skip
    stats=dict(stat=[nodes,leaves,skip,level,polished],low=str(worst),
        chunks=[[leaves,hf.hexdigest()]] if leaves else [],geometry=geometry,
        wall=round(time.monotonic()-wall,3),cpu=round(time.process_time()-tm,3))
    return stats,bytes(trace),stack
