"""Ranks for the two-generator Hurwitz presentation, no dependencies.
From the repository root, run python3 astra/odd-tower.py (Python 3.9+).
An optional argument overrides the path to hurwitz-two-generator.m.
All field computations are exact, with t^4=t+1 over F_2.
"""
from itertools import product
from pathlib import Path
import ast, re, sys

def relations(path):
    text=path.read_text().split('FreeGroup(2);')[1]
    definitions,rest=text.split('G := quo<F |')
    names={'A':(1,), 'B':(2,)}
    def inv(w):return tuple(-x for x in w[::-1])
    def read(node):
        if isinstance(node,ast.Name): return names[node.id]
        if isinstance(node,ast.Tuple):
            a,b=map(read,node.elts)
            return inv(a)+inv(b)+a+b
        assert isinstance(node,ast.BinOp)
        a=read(node.left)
        if isinstance(node.op,ast.Mult):return a+read(node.right)
        assert isinstance(node.op,ast.Pow)
        n=ast.literal_eval(node.right)
        return a*n if n>=0 else inv(a)*(-n)
    def parse(word):
        w=read(ast.parse(word.strip().replace('^','**'),mode='eval').body)
        stack=[]
        for x in w:
            if stack and stack[-1]==-x:stack.pop()
            else:stack.append(x)
        return tuple(stack)
    for line in definitions.splitlines():
        if ':=' in line:
            n,e=line.rstrip(';').split(':=')
            names[n.strip()]=parse(e)
    rels=[parse(l.strip().rstrip(',')) for l in rest.split('>;')[0].splitlines()
          if l.strip() and not l.strip().startswith('//')]
    assert len(rels)==74
    return rels

def mul(a,b):
    x=0
    while b:
        if b&1:x^=a
        b>>=1
        a=(a<<1)^(19 if a&8 else 0)
    return x
powers=[1]
for _ in range(14):powers.append(mul(2,powers[-1]))
assert len(set(powers))==15
tables=[bytes([mul(x,y) for y in range(16)]+[0]*240) for x in range(16)]
inv=[0]+[list(t[:16]).index(1) for t in tables[1:]]
def scale(row,x):
    return int.from_bytes(row.translate(tables[x]),'little')
def reduce_rows(rows,basis,n):
    for row in rows:
        z=int.from_bytes(row,'little')
        while z:
            i=(z.bit_length()-1)//8
            x=z>>(8*i)
            if i not in basis:
                v=scale(z.to_bytes(n,'little'),inv[x]).to_bytes(n,'little')
                basis[i]=[scale(v,c) for c in range(16)]
                break
            z^=basis[i][x]

def matrices(p):
    """Two linear lifts in paired coordinates before permuting b."""
    def prod(g,h):
        return [[sum(x*y for x,y in zip(row,col))%p for col in zip(*h)] for row in g]
    def block(g):
        return [[e for a in row for e in a[i]] for row in g for i in range(2)]
    I=[[1,0],[0,1]]
    Z=[[0,0],[0,0]]
    neg=lambda a:[[-x%p for x in row] for row in a]
    i=[[0,1],[-1,0]]
    j=[[1,1],[1,-1]] if p==3 else [[2,0],[0,-2]]
    k=prod(i,j)
    s=[[sum(M[a][b] for M in [I,i,j,k])*pow(2,-1,p)%p for b in range(2)] for a in range(2)]
    sb=[[s[1][1],-s[0][1]],[-s[1][0],s[0][0]]]
    s2=prod(s,s)
    ai=prod(sb,i)
    J=block([[Z,Z,I],[Z,neg(I),Z],[I,Z,Z]])
    d=block([[ai,Z,Z],[Z,prod(ai,sb),Z],[Z,Z,ai]])
    T=block([[I,neg(I),s2],[Z,I,I],[Z,Z,I]])
    R2=block([[I,Z,Z],[Z,s2,Z],[Z,Z,I]])
    return prod(J,d),prod(J,prod(T,R2))

def even(g,p,parameter):
    pts=list(product(range(p),repeat=3))
    neg=lambda a:tuple(-x%p for x in a)
    idx=[a for a in pts if a<=neg(a)]
    k=len(idx)
    n={a:i for i,a in enumerate(idx)}
    out=[bytearray(k) for _ in idx]
    def dot(a,b):return sum(x*y for x,y in zip(a,b))
    for a in pts:
        h=n[min(a,neg(a))]
        for b in pts:
            w=[a[0],b[2],a[1],b[1],a[2],b[0]]
            u=[dot(r,w)%p for r in g]
            c=u[0],u[2],u[4]
            if c in n:
                e=u[5],u[3],u[1]
                x=(dot(e,c)-dot(b,a))*pow(2,-1,p)*parameter%p
                out[n[c]][h]^=powers[x*(15//p)]
    assert list(out[0])==[1]+[0]*(k-1)
    return tuple(bytes(x) for x in out)

def rank_pair(gs,rels,twist,simple):
    # Store each word operator g alongside its two Fox derivatives.
    n=len(gs[0])-int(simple)
    W=3*n
    def unit(i):return bytes(i)+b'\1'+bytes(W-1-i)
    identity=tuple(unit(i) for i in range(n))
    def compose(a,b):
        d={}
        result=[]
        for row in a:
            z=int.from_bytes(bytes(n)+row[n:],'little')
            for j,x in enumerate(row[:n]):
                if x:
                    if (j,x) not in d:d[j,x]=scale(b[j],x)
                    z^=d[j,x]
            result.append(z.to_bytes(W,'little'))
        return tuple(result)
    letters={}
    for j,g in enumerate(gs,1):
        mat=tuple(r[int(simple):].translate(tables[powers[twist*5]])+unit(i+j*n)[n:]
                  for i,r in enumerate(g[int(simple):]))
        letters[j]=mat
        # Make the inverse Fox operator [A^-1 | A^-1 | 0] in characteristic 2.
        power=identity
        for _ in range([6,9][j-1]-1):power=compose(mat,power)
        assert all(row[:n]==base[:n] for row,base in zip(compose(mat,power),identity))
        letters[-j]=tuple(row[:n]+bytes((j-1)*n)+row[:n]+bytes((2-j)*n) for row in power)
        assert compose(letters[-j],mat)==identity
    cache={():identity}
    def word(w):
        if w not in cache:
            if len(w)==1:cache[w]=letters[w[0]]
            else:
                j=len(w)//2
                cache[w]=compose(word(w[:j]),word(w[j:]))
        return cache[w]
    basis={}
    for rel in rels:
        rows=word(rel)
        assert all(row[:n]==base[:n] for row,base in zip(rows,identity))
        reduce_rows([row[n:] for row in rows],basis,2*n)
    return len(basis),n-len(basis)

def opposite_matrix(g):
    # Square of coefficients has parameter 2, which is a nonsquare.
    # Duality uses the negative parameter, i.e. fourth powers at 5.
    return [row.translate(bytes([powers[(4*powers.index(x))%15] if x else 0 for x in range(16)]+[0]*240)) for row in g]
def back_row(g,order):
    a=opposite_matrix(g)
    mat=[bytes([int(i==j) for i in range(len(g))]) for j in range(len(g))]
    for _ in range(order-1):
        v=[]
        for r in a:
            z=0
            for x,w in zip(r,mat):z^=scale(w,x)
            v.append(z.to_bytes(len(g),'little'))
        mat=v
    return bytes([r[0] for r in mat[1:]])
def large(gs,rels):
    rows=[back_row(g,o) for g,o in zip(gs,[6,9])]
    n=len(gs[0])+1
    mat=[(bytes([1])+b+b'\0',)+tuple(b'\0'+r[1:]+r[:1] for r in g[1:])+(bytes(n-1)+b'\1',) for g,b in zip(gs,rows)]
    def prod(a,b):
        r=[]
        for line in a:
            x=0
            for y,t in zip(line,b):
                if y:x^=scale(t,y)
            r.append(x.to_bytes(n,'little'))
        return tuple(r)
    unit=tuple(bytes(i)+bytes([1])+bytes(n-i-1) for i in range(n))
    invmat={}
    for i,g in enumerate(mat,1):
        invmat[i]=g
        xs=[unit]
        for j in range([6,9][i-1]):xs.append(prod(g,xs[-1]))
        assert all(x[:-1]==y[:-1] for x,y in zip(xs[-1],unit)) and xs[-1][1:]==unit[1:]
        z=xs[-1][0][-1]
        invmat[-i]=(xs[-2][0][:-1]+bytes([xs[-2][0][-1]^z]),)+xs[-2][1:]
        assert prod(g,invmat[-i])==unit
    cache={():unit}
    def word(w):
        if w not in cache:
            if len(w)==1:cache[w]=invmat[w[0]]
            else:cache[w]=prod(word(w[:len(w)//2]),word(w[len(w)//2:]))
        return cache[w]
    equations=set()
    for w in rels:
        z=word(w)
        assert z[1:]==unit[1:] and z[0][:-1]==unit[0][:-1]
        equations.add((sum(abs(t)==1 for t in w)%2,sum(abs(t)==2 for t in w)%2,z[0][-1]))
    print('constraints',equations,flush=True)
    sol=[(x,y) for x,y in product(range(16),repeat=2) if all((i*x)^(j*y)==z for i,j,z in equations)]
    assert sol==[(6,0)]
    print('solution',sol,flush=True)
    return [(g[0][:-1]+bytes([u]),)+g[1:] for g,u in zip(mat,sol[0])]

if __name__=='__main__':
    path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parents[1]/'hurwitz-two-generator.m'
    rels=relations(path)
    print('p  parameter  twist  rank(Y), h1(Y)  rank(S), h1(S)')
    for p in [3,5]:
        d=(p**3+1)//2
        for parameter in [1,2]:
            gs=[even(g,p,parameter) for g in matrices(p)]
            for twist in [0,1,2]:
                yr,sr=[rank_pair(gs,rels,twist,i) for i in (False,True)]
                print(p,parameter,twist,yr,sr,flush=True)
                assert yr[0]==d-int(twist==parameter)
                assert sr[0]==d-1-int(twist==0)
            if p==5 and parameter==1:
                w=large(gs,rels)
                rank,h=rank_pair(w,rels,1,False)
                print('W columns, rank, h1:',2*(d+1),rank,h,flush=True)
                assert (rank,h)==(62,2)
    print('All checks passed.')
