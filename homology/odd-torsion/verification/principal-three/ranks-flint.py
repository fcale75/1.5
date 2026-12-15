# local replica of principal-three/ranks.m using python-flint
import sys, random
from flint import fmpz_mat, nmod_mat, fmpz
from math import gcd
random.seed(71717)
job=sys.argv[1]
f=open('rows-%s.txt'%job); n,tw=map(int,f.readline().split()); rows=[]
for line in f:
    v=list(map(int,line.split()))
    if not v: continue
    assert len(v)==n
    if tw==0: rows.append(v)
    else:
        a=v[:]; b=v[:]
        for j in range(0,n,2):
            a[j+1]=-v[j+1]; b[j]=v[j+1]; b[j+1]=v[j]-v[j+1]
        rows.append(a); rows.append(b)
out=[]
for p in [5,7,11,13,2,3]:
    r=nmod_mat(len(rows),n,[x%p for row in rows for x in row],p).rank()
    out.append("TRUE_RELATION_BOUND %s %d %d"%(job,p,n-r))
g=0; inds=list(range(len(rows)))
for p in [97,101,103,107,109,113,127,131,137,139]:
    random.shuffle(inds)
    # greedy independent rows mod p: pivots of transpose
    M=nmod_mat(n,len(rows),[rows[i][j]%p for j in range(n) for i in inds],p)
    E,r=M.rref()
    if r<n: out.append("RANK_DEFECT %d %d"%(p,n-r)); break
    piv=[]
    for i in range(n):
        j=0
        while int(E[i,j])==0: j+=1
        piv.append(inds[j])
    D=abs(int(fmpz_mat([rows[i] for i in piv]).det())); assert D>0
    while D%2==0: D//=2
    while D%3==0: D//=3
    g=gcd(g,D)
    if g==1: break
if g>0: out.append("PRIME_TO_SIX %s %d"%(job,g))
print("\n".join(out),flush=True)
