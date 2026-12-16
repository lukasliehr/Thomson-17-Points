"""Small replay of the tree decisions, prices and proof hashes.
Only fragment sizes and digests are retained. The stored split stream is optional.
"""
from domains import *
import engine,hashlib,lzma,argparse,time,multiprocessing as mp
import heapq
if not __debug__: raise RuntimeError('Assertions required')
def read(path,i):
    m=json.loads((path/f'g{i:02}.json').read_text())
    assert m['spec']==engine.spec(i)
    assert m['angles'] in (0,1)
    order=[''];by={};total=[0,0,0]
    for k,item in m['parts']:
        assert k==order.pop() and k not in by
        if item is None:
            by[k]=None;continue
        n,l,u,h,j,c,r,children=item
        assert all(type(v)==int and v>=0 for v in (n,l,u,h,j,children))
        assert l+u<=n and children in (0,1,2)
        assert Q(c)>0 and (r[-1][0]if r else 0)==l
        assert k or n==m['initial']
        by[k]=item
        for x in reversed(range(children)):order.append(k+str(x))
        for t,x in enumerate((n,l,u)):total[t]+=x
    assert not order and total==m['tally'][:3]
    assert sum(v is None for v in by.values())==m['pending']
    return by,m

def replay(job):
    idx,k,angles,stack,item=job
    n,l,u,h,j,minimum,chunks,children=item
    m=engine.solver(idx)
    depth=leaves=skip=polished=geometry=0
    hf=hashlib.sha256();chunk=0;worst=Q(1)
    stream=bytearray()
    for count in range(n):
        c,V,d=stack.pop()
        depth=max(d,depth)
        if not m.trim(c):
            stream.append(253);skip+=1
            continue
        if angles and not m.angle(c):
            stream.append(252);skip+=1;geometry+=1
            continue
        assert (c[:,0]<c[:,1]).all() and (c[:,1]<=32).all()
        raw,v=m.candidate(c,V)
        refined=False
        result=m.price(v,c) if raw>0 else None
        if not result and raw>=-.0005:
            refined=True
            raw=m.polish(v);polished+=1
            if raw>0:result=m.price(v,c)
        if result is not None:
            margin,buf=result
            assert margin>0
            stream.append(254 if refined else 255)
            leaves+=1;worst=min(worst,margin)
            hf.update(buf)
            if leaves==chunks[chunk][0]:
                assert hf.hexdigest()==chunks[chunk][1],('factor digest',idx,k,count)
                hf=hashlib.sha256();chunk+=1
        else:
            tag,split,left=m.split(v,c)
            assert 0<=tag<136 and c[tag,0]<split<c[tag,1]
            stream.extend((tag,split+64*int(refined)+128*int(left)))
            # The floating choice is advisory. Both subranges of the integer interval enter the stack.
            for side in ([1,0] if left else [0,1]):
                b=c.copy();b[tag,side]=split
                stack.append((b,v,d+1))
    assert [leaves,skip,depth,polished]==[l,u,h,j]
    assert chunk==len(chunks) and worst==Q(minimum)
    if children==0:
        assert not stack
        parts=[]
    elif children==1:
        assert stack
        parts=[stack]
    else:
        cut=max(1,min(6,len(stack)//3))
        assert cut<len(stack)
        parts=[stack[cut:],stack[:cut]]
    return parts,geometry,bytes(stream)

def verify(src,n,partial=False,select=None):
    engine.prepare(True)
    ids=engine.active_ids()
    if select:
        assert partial and all(i in ids for i in select)
        ids=select
    wall=time.monotonic();remaining=0;totals=[0]*4
    tasks=[];jobs={};verified={};trees={};meta={};out={};cost={}
    def enqueue(i,k,stack):
        heapq.heappush(tasks,(-cost[i,k],i,k,stack))
    for i in ids:
        by,m=read(src,i);meta[i]=m
        assert partial or not m['pending']
        verified[i]=[0]*4;trees[i]=by;out[i]={}
        # Process the longest pending chain early. This changes only the
        # order in which the already required fragments are checked.
        for k,r in reversed(m['parts']):
            cost[i,k]=0 if r is None else r[0]+max(cost.get((i,k+'0'),0),cost.get((i,k+'1'),0))
        enqueue(i,'',[(engine.initbox(),None,0)])
    step=0
    with mp.get_context('fork').Pool(n)as pool:
        while tasks or jobs:
            for q,v in list(jobs.items()):
                if not v.ready():continue
                del jobs[q]
                idx,k=q
                r,g,tr=v.get()
                item=trees[idx].pop(k)
                out[idx][k]=tr
                for z,x in enumerate(item[:3]+[g]):verified[idx][z]+=x
                step+=1
                for j,part in enumerate(r):enqueue(idx,k+str(j),part)
                if not trees[idx]:
                    print('Verified',idx,verified[idx],round(time.monotonic()-wall,1),flush=True)
                if step%100==0:print('checked parts',step,'nodes',sum(x[0]for x in verified.values()),'seconds',round(time.monotonic()-wall,1),flush=True)
            while tasks and len(jobs)<n:
                _,idx,k,stack=heapq.heappop(tasks)
                assert (idx,k) not in jobs
                data=trees[idx][k]
                if data is None:
                    assert partial
                    remaining+=len(stack)
                    del trees[idx][k]
                    continue
                jobs[idx,k]=pool.apply_async(replay,((idx,k,bool(k) and meta[idx]['angles'],stack,data),))
            if jobs:time.sleep(.025)
    for i in ids:
        assert not trees[i] and verified[i]==meta[i]['tally']
        tr=b''.join(out[i][k]for k in sorted(out[i]))
        assert hashlib.sha256(tr).hexdigest()==meta[i]['digest']
        path=src/f'g{i:02}.xz'
        if path.exists():assert lzma.decompress(path.read_bytes())==tr
        for k,x in enumerate(verified[i]):totals[k]+=x
    if partial:print('Verified only the submitted fragments. Pending boxes',remaining,'groups examined',len(ids),'totals',totals)
    else:
        assert not remaining and totals[0]+len(ids)==2*(totals[1]+totals[2])
        print('PASS all grouped continua',len(ids),'nodes, price leaves, geometric leaves, angle leaves',totals,'elapsed',round(time.monotonic()-wall,1))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('directory',type=Path);p.add_argument('workers',type=int)
    p.add_argument('--partial',action='store_true');p.add_argument('--ids',type=int,nargs='*')
    a=p.parse_args()
    verify(a.directory,a.workers,a.partial,a.ids)
