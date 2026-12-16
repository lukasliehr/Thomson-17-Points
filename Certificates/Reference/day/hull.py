"""Three supporting-plane checks, an optional description of the ring solution."""
from rings import Box, Q
from itertools import combinations
def dot(x,y):return sum(u*v for u,v in zip(x,y,strict=True))
def sub(x,y):return [u-v for u,v in zip(x,y,strict=True)]
def cross(u,v):return [u[k-2]*v[k-1]-u[k-1]*v[k-2]for k in range(3)]
def check():
    h=Box('0.60955','0.60956');z=Box(0)
    r=(1-h*h).sqrt()
    a=(Box(5).sqrt()-1)*Q(1,4);b=(-Box(5).sqrt()-1)*Q(1,4)
    cos=(Box(1),-b,a,-a,b,Box(-1),b,-a,a,-b)
    sin=[z if k%5==0 else (1 if k<5 else -1)*(1-c*c).sqrt()for k,c in enumerate(cos)]
    pt=[(z,z,Box(1)),(z,z,Box(-1))]
    for w,t,k in [(r,h,0),(r,-h,0),(Box(1),z,1)]:
        for i in range(k,10,2):pt.append((w*cos[i],w*sin[i],t))
    for tr in [(0,2,3),(2,3,12),(2,16,12)]:
        x,y,v=[pt[i]for i in tr]
        normal=cross(sub(y,x),sub(v,x))
        sides=[dot(normal,sub(q,x))for i,q in enumerate(pt) if i not in tr]
        assert all(w.l>0 for w in sides) or all(w.h<0 for w in sides)
    faces=set()
    for pole in (0,1):
        for i in range(5):
            u,v=2+5*pole+i,2+5*pole+(i+1)%5
            for tr in [(pole,u,v),(u,v,12+i),(u,12+(i-1)%5,12+i)]:
                faces.add(tuple(sorted(tr)))
    assert len(faces)==30 and len({e for t in faces for e in combinations(t,2)})==45
    print('PASS 3 face types, 30 triangular faces and 45 hull edges.')
if __name__=='__main__':check()
