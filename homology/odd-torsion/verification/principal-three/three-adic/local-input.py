from pathlib import Path
import json, numpy as np
from covers import read_stage
p=Path('adic27.g')
raw=np.array(json.loads(p.read_text().split(':=')[1].split(';')[0]),dtype=np.int64)%9
assert (raw%3==np.array(json.load(open('matrices.txt')))).all()
I=np.eye(6,dtype=np.int64);J=np.block([[0*I[:3,:3],I[:3,:3]],[-I[:3,:3],0*I[:3,:3]]])
def inv(x):return -J@x.T@J%9
def ev(w,X,Y):
    g=I
    for a in w:g=(g@(X[a-1] if a>0 else Y[-a-1]))%9
    return g
ws,_=json.load(open('parent.json'));X=raw;ds=[0,1,0,0,0]
for st in range(7):
    if st:
        _,_,ws=read_stage(f'stage-2-{st}.txt')
    Y=[inv(y) for y in X];X=[ev(w,X,Y) for w in ws]
    ds=[sum((1 if a>0 else -1)*ds[abs(a)-1] for a in w)%3 for w in ws]
    for x in X:assert ((x.T@J@x-J)%9==0).all()
def encode(x,delta):
    return list(map(int,x[:3,:3].flat))+[int(x[i,j+3]) for i in range(3) for j in range(i+1)]+[int(x[3+i,j]) for i in range(3) for j in range(i+1)]+[delta]
def decode(v):
    x=0*I;x[:3,:3]=np.array(v[:9]).reshape(3,3);x[3:,3:]=-x[:3,:3].T
    for z,(i,j) in enumerate((i,j) for i in range(3) for j in range(i+1)):
        x[i,j+3]=x[j,i+3]=v[9+z];x[3+i,j]=x[3+j,i]=v[15+z]
    return x
def shear(ds):
    x=I.copy()
    for z,(i,j) in enumerate((i,j) for i in range(3) for j in range(i+1)):
        x[3+i,j]=x[3+j,i]=ds[z]
    return x
vs=np.eye(22,dtype=np.int64);D=vs[:6,:6]
with open('ternary-input.txt','w') as f:
    for x,delta in zip(X,ds):
        x=x if x[0,0]%3==1 else -x%9
        a=encode(x,0)[15:21];a=[t%3 for t in a];t=shear(a);v=(x@inv(t)-I)%9;assert (v%3==0).all()
        v=encode(v//3,delta);assert (((I+3*decode(v))@t-x)%9==0).all()
        print(*a,*v,file=f)
    for d in D:
        s=shear(d);iv=inv(s)
        images=[np.array(encode(s@decode(v)@iv,int(v[21])))%3 for v in vs]
        for row in np.array(images).T:print(*row,file=f)

raw=[list(map(int,l.split())) for l in Path('ternary-input.txt').read_text().splitlines()]
with open('ab-mixed-input.txt','w') as f:
 for r in raw[:295]:print(*r[:6],r[-1],*r[6:-1],file=f)
 for i in range(6):
  for row in raw[295+22*i:295+22*i+21]:print(*row[:21],file=f)
 for i in range(21):print(*[int(i==j) for j in range(21)],file=f)
