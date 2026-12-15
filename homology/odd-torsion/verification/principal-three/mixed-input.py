from pathlib import Path
import json
from covers import read_stage,charvals
words,_=json.load(open('parent.json'))
def evaluation(w,vals):return sum((1 if a>0 else -1)*vals[abs(a)-1] for a in w)%3
delta=[evaluation(w,[0,1,0,0,0]) for w in words]
for step in range(1,7):
    matrices,rel,words=read_stage(f'stage-2-{step}.txt')
    delta=[evaluation(w,delta) for w in words]
    assert all(evaluation(w,delta)==0 for w in rel)
chars=[charvals(matrices,j) for j in range(5)]
def mult(a,b,v,w):return [(a*x+b*y)%3 for x,y in zip(v,w)]
rows=[mult(1,1,delta,chars[j]) for j in (0,1,2,3,4)]
rows.extend(mult(1,2,delta,chars[j]) for j in (1,4))
# Verify the six additive coordinates and the dyadic character span rank seven.
vs=[[m[0]*m[(i+3)*6+j]%3 for m in matrices] for i in range(3) for j in range(i+1)]
base={}
for v in vs+[delta]:
    for i,z in enumerate(v):
        if z:
            if i not in base:base[i]=[(x*z)%3 for x in v];break
            v=[(a-z*b)%3 for a,b in zip(v,base[i])]
assert len(base)==7
s=Path('tower-input.txt').read_text().splitlines()
s=s[:1]+[' '.join(map(str,v)) for v in rows]+s[6:]
Path('mixed-input.txt').write_text('\n'.join(s)+'\n')
