"""One fixed three-point inequality and a rank-three comparison. All tables derived by curves.py."""
import ctypes as ct, multiprocessing as mp, sys, time, os, numpy as np
from pathlib import Path
if not __debug__: raise RuntimeError('Assertions required')
lib=ct.CDLL('./rank.so')
lib.screen.argtypes=[ct.c_int,ct.c_char_p,ct.c_int,ct.c_int64,ct.c_double,ct.c_char_p]
def run(chunk):
 out=ct.create_string_buffer(len(chunk)//25)
 lib.screen(len(out),chunk,iterations,0,0.65,out)
 ids=np.frombuffer(out.raw,'u1')
 return np.bincount(ids,minlength=iterations+1),np.frombuffer(chunk,'V25')[ids==0].tobytes()
if __name__=='__main__':
 f,source,dest,it,n,limit=sys.argv[1:]
 lib.supports(f.encode())
 iterations=int(it)
 t=time.time()
 with mp.get_context('fork').Pool(int(n)) as pool:
  for i in range(7):
   data=Path(f'{source}{i}.g6').read_bytes()
   assert len(data)%25==0
   if int(limit)>0:
    data=np.random.default_rng(42).permutation(np.frombuffer(data,'V25'))[:int(limit)].tobytes()
   H=np.zeros(iterations+1,dtype='i8')
   with open(f'{dest}{i}.g6','wb') as stream:
    for hist,left in pool.imap(run,(data[p:p+25600] for p in range(0,len(data),25600))):
     H+=hist
     stream.write(left)
   assert H.sum()*25==len(data)
   print(i,'input',H.sum(),'left',H[0],'iterations',H[1:].tolist(),'elapsed',round(time.time()-t,2),flush=True)
