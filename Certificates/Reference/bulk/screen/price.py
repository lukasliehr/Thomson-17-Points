"""Deterministic proposal followed by a fixed-point rejection test."""
import numpy as np
from fractions import Fraction as Q
import ctypes as ct, time, sys, multiprocessing as mp
from pathlib import Path
from functools import lru_cache
import table
if not __debug__: raise RuntimeError('Assertions required')
U=Q(106050404829,10**9)
A,B=Q(33,100),Q(367,500)
TYPES=[(Q(56,100),B),(A,B),(A,B),(Q(-1),Q(-23,100))]
for m in range(1,7):
    TYPES.append((2*m*A*A/(1+(m-1)*B)-1,Q(295,1000) if m==1 else A))
def decode(raw,d):
    assert len(raw)%25==0
    data=np.frombuffer(raw,'u1').reshape(-1,25)
    assert np.all(data[:,0]==80) and np.all(data[:,24]==10)
    bits=data[:,1:24]-63
    assert np.all(bits<64) and np.all((bits[:,-1]&3)==0)
    pairs=np.unpackbits(bits[:,:,None],axis=2)[:,:,2:].reshape(len(data),-1)[:,:136]
    a=np.zeros((len(data),17,17),'u1')
    a[:,*np.tril_indices(17,-1)]=pairs
    a+=a.transpose(0,2,1)
    deg=a.sum(axis=1)
    assert np.all(deg>=4) and np.all(deg<=6)
    assert np.all(deg.sum(axis=1)==2*(45-d))
    m=a@a
    assert np.all((m<=2)|(a==0))
    assert np.all((m*a).sum(axis=(1,2))==6*(30-2*d))
    slots=np.where(a>0,m,3+m)
    return slots[:,*np.triu_indices(17,1)].astype('u1',copy=False).copy(order='C')

@lru_cache(None)
def kernel(d,depth=4,mode='fast'):
    lib=ct.CDLL(f'./lib17_{d}_{mode}.so')
    fast=lib.minimize
    fast.restype=ct.c_double
    fast.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_int,ct.c_double,ct.c_int]
    check=lib.check_bound
    check.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_int64),ct.c_char_p,ct.c_char_p,ct.c_char_p,ct.c_char_p]
    check.restype=ct.c_int64
    ranks=bytes([9,3,4,3,2,4][:d])
    coeff,rows=table.table(d,depth,TYPES)
    def verifier(buf,slots,cuts=None):
        assert len(buf)==2*sum(ranks)*17 and len(slots)==136
        assert cuts is None or len(cuts)==272
        return Q(check(d,rows,len(TYPES),coeff,slots,ranks,buf,cuts),1<<42)
    return verifier,fast,np.array(TYPES,float),ranks

def work(job):
    raw,d=job
    ids=decode(raw,d)
    keys=raw.splitlines()
    assert len(keys)==len(ids)
    hist=[0,0,0]; worst=Q(1)
    kk=[(k,*kernel(k)) for k in (5,6)]
    vals=[np.empty((sum(row[-1]),17)) for row in kk]
    failed=[]
    for slot,key in zip(ids,keys):
        for (k,v,fast,types,ranks),V in zip(kk,vals):
            g=types[slot]
            score=fast(g.ctypes.data,V.ctypes.data,115,135,90,.024,1)
            if score<=0:continue
            q=np.rint(V*32768)
            if not (np.all(q<32768) and np.all(q>=-32768)):continue
            b=v(q.astype('<i2').tobytes(),slot.tobytes())
            if b>U:
                hist[k-5]+=1
                worst=min(worst,b-U)
                break
        else:
            hist[2]+=1
            failed.append(key+b'\n')
    return hist,worst,b''.join(failed)
if __name__=='__main__':
    source,dest,n=sys.argv[1:]
    kernel(5);kernel(6)
    t=time.time()
    with mp.get_context('fork').Pool(int(n)) as pool:
        for i in range(7):
            data=Path(f'{source}{i}.g6').read_bytes()
            assert len(data)%25==0
            H=np.zeros(3,dtype='i8'); bound=Q(1)
            with open(f'{dest}{i}.g6','wb') as stream:
                for hist,w,left in pool.imap(work,((data[p:p+3200],i) for p in range(0,len(data),3200))):
                    H+=hist
                    bound=min(w,bound)
                    stream.write(left)
            assert H.sum()*25==len(data)
            print(i,'input',H.sum(),'pass5',H[0],'pass6',H[1],'left',H[2],'min margin',bound,'elapsed',round(time.time()-t,2),flush=True)
