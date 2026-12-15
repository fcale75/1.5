import json, re
from pathlib import Path
def read_stage(path):
    raw = Path(path).read_text().strip()
    return json.loads('['+re.sub(r'\]\s*\n\s*\[','],[',raw)+']')
def charvals(matrices,rank):
    diag=[(0,0,0),(1,0,0),(1,1,0),(1,2,0),(1,1,1)][rank]
    out=[]
    for m in matrices:
        a=m[0]
        M=[[a*m[6*i+j]%3 for j in range(6)] for i in range(6)]
        assert all(M[i][j]==(i==j) for i in range(6) for j in range(6) if i<3 or j>=3)
        assert all(M[i+3][j]==M[j+3][i] for i in range(3) for j in range(3))
        out.append(sum(diag[i]*M[i+3][i] for i in range(3))%3)
    assert (any(out))==bool(rank)
    return out
