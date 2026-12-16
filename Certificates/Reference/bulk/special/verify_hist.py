"""Exact conditional pair-histogram certificate verifier. Run with assertions enabled.
Uses sibling counts/verify.py and counts/ref/ of this study. No solver required.
"""
from pathlib import Path
from fractions import Fraction as R
import math,sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'counts'))
from verify import Face, Q, X,Y,Z, rat, eval_cheb, test_box, leg
from check_stats import gram
from check_cross import positive
if not __debug__: raise RuntimeError("Run without -O")

def rational(q):
 return R(int(q.numerator),int(q.denominator))

class Histogram(Face):
 def __init__(self,path):
  super().__init__(path)
  data=json.loads(Path(path).read_text())
  assert self.n==17 and not self.factors and not any(self.linear)
  self.pairs=math.comb(self.n,2)
  self.tests=data['name'].split(',')
  unit=2**data['scale']
  self.mu=[Q(y,unit) for y in data['coeff']]
  self.table=[]
  if self.tests==['bins']:
   self.tests=[]
   self.table=[Q(y,unit) for y in data['pair_table']]
   assert len(self.table)==70
  assert len(self.mu)==len(self.tests) and all(t>=0 for t in self.mu)
  self.share=[[[Q(y,unit) for y in row] for row in slot] for slot in data['shares']]
  assert len(self.share)==2 and all(len(slot)==3 and all(1<=len(row)<=24 for row in slot) for slot in self.share)
  self.pairloss=Q(data['pair_loss'],unit)
  assert self.pairloss>=0
  self.a=self.box[0][1];self.b=self.box[1][1]
  assert 0<self.a<self.b<1
  self.deg=data['degree'];self.common=data['common'];self.gap=list(map(rat,data['gap']))
  assert self.deg in ([4,6],[4,5]) and len(self.common)==2 and all(type(t)==int and 0<=t<=6 for t in self.common)
  if self.table:
   assert self.deg==[4,6] and self.common==[6,2]
  assert -1<=self.gap[0]<=self.a<=self.gap[1]<=self.b
  print('Assumptions',self.n,self.box,self.deg,'maximum common',self.common,'no-common gap',self.gap,flush=True)
  self.typed=data.get('degree_psd',[])
  if self.typed:
   assert self.deg==[4,5]
   self.free=[Q(v,unit) for v in data['free']]
   self.typed=[gram(R,2,unit) for R in self.typed]
   print('Additional hypothesis m = 42, hence six 4s and twelve 5s',flush=True)
 def value(self,e,c,d,test):
  vals={
   'm':Q(e),
   'H':e*(Q(c,3)-2)+Q(4*self.n-8,self.pairs),
   'n4':e*(Q(d,2)-11)+Q(15*self.n,self.pairs),
   'F':Q(int(e==0 and c==0)),
   'c3':Q(int(e==0 and c==3)),
   'n1':Q(int(e==0 and c==1)),
   'e0':Q(int(e==1 and c==0)),
  }
  s=1 if '+' in test else -1
  k,v=test.split('+' if s>0 else '-')
  return s*(vals[k]-rat(v)/self.pairs)
 def check_pairs(self):
  leaves=0
  for e in range(2):
   for c in range(self.common[e]+1):
    for d in range(2*self.deg[0],2*self.deg[1]+1):
     counts=[self.n-2-d+2*e+c,d-2*e-2*c,c]
     if min(counts)<0: continue
     A,B=self.box[e]
     lo,hi=A,B
     if c==0:
      if e: lo=max(lo,self.gap[1])
      else: hi=min(hi,self.gap[0])
     else: lo=max(lo,2*c*self.a**2/(1+(c-1)*self.b)-1)
     if lo>hi: continue
     left,right=(rational((2*t-A-B)/(B-A)) for t in (lo,hi))
     penalty=sum(mu*self.value(e,c,d,t) for mu,t in zip(self.mu,self.tests))
     if self.table:
      penalty+=self.table[35*e+7*(d-8)+c]
     p=sum(m*eval_cheb(X,h) for m,h in zip(counts,self.share[e]))
     if self.typed:
      k0,k1,k2,k3=self.free
      penalty+=k0*(int(d==8)-Q(15,self.pairs))+k1*(int(d==9)-Q(72,self.pairs))
      penalty+=k2*(e-Q(42,self.pairs))+k3*(e*(d-8)-Q(60,self.pairs))
      t=(A+B+(B-A)*X)*Q(1,2)
      for F,P in zip(self.typed,leg(t,len(self.typed))[1:]):
       p+=2*F[int(d==10)][int(d>=9)]*P+(6*F[0][0]+12*F[1][1])/self.pairs
     # Weighted sum of shares plus weighted graph statistics <= pairloss.
     leaves+=positive(self.pairloss-penalty-p,left,right)
  print('pair partitions',leaves,flush=True)
 def polynomial(self,j):
  p,det=super().polynomial(j)
  for i,t in enumerate((X,Y,Z)):
   e=int(i>=3-j)
   p+=eval_cheb(2*t-1,self.share[e][j-e])
  return p,det
 def check(self,exe):
  self.check_pairs()
  U=Q(106050404829,10**9)
  raw=self.C*self.c-self.n*sum(self.Z)
  loss=Q(0); preloss=Q(1,2*10**7) if self.table else Q(0)
  for j in range(4):
   P,D=self.polynomial(j)
   v,nn=test_box([j],P+preloss,D,exe)
   v+=preloss
   print('  subdivisions',nn,'loss',v,flush=True)
   loss=max(loss,v)
  B=raw-self.C*loss-self.pairs*self.pairloss
  print('bound',B,'margin',B-U,flush=True)
  if self.table:
   print('PASS histogram base margin',B-U,flush=True)
   return B-U
  assert B>U
  print('PASS conditional exclusion',self.tests, 'above target by at least',int((B-U)*10**9),'units of 1e-9',flush=True)
if __name__=='__main__':
 for p in sys.argv[2:]:Histogram(p).check(Path(sys.argv[1]).resolve())
