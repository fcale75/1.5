from covers import read_stage,charvals
import json
from pathlib import Path
mat,rr,w=read_stage('stage-2-6.txt')
def line(f,row):f.write(' '.join(map(str,row))+'\n')
with open('tower-input.txt','w') as f:
    line(f,[len(mat),len(rr)])
    for j in range(5):line(f,charvals(mat,j))
    for w in rr:line(f,[len(w),*w])
    for step in reversed(range(1,7)):
        dest,ws=read_stage(f'transfer-2-{step}.txt')
        line(f,[len(dest),len(dest[0])])
        for i in range(len(dest)):
            for g,w in enumerate(ws[i]):line(f,[dest[i][g]-1,len(w),*w])
    _,rr=json.load(open('parent.json'))
    line(f,[len(rr)])
    for w in rr:line(f,[len(w),*w])

with open('stage-words.txt','w') as f:
    for step in reversed(range(1,7)):
        _,_,words=read_stage(f'stage-2-{step}.txt')
        line(f,[len(words)])
        for w in words:line(f,[len(w),*w])
