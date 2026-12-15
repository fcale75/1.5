import re,sys
src=open('/sessions/tender-exciting-turingc69551/mnt/CSP/galois/jobs/s1/hurwitz-two-generator.m').read()
def red(w):
    o=[]
    for x in w:
        if o and o[-1]==-x: o.pop()
        else: o.append(x)
    return tuple(o)
class W:
    def __init__(s,w): s.w=red(w)
    def __mul__(s,t): return W(s.w+t.w)
    def inv(s): return W(tuple(-x for x in reversed(s.w)))
    def __pow__(s,n):
        if n<0: return s.inv()**(-n)
        r=W(())
        for _ in range(n): r=r*s
        return r
def comm(a,b): return a.inv()*b.inv()*a*b
A=W((1,));B=W((2,))
def build(textwords):
    env={'A':A,'B':B,'comm':comm}
    pre=src.split('G := quo<F |')[0].split('FreeGroup(2);')[1]
    for line in pre.strip().split('\n'):
        line=line.strip().rstrip(';')
        if not line or line.startswith('//'): continue
        n,e=line.split(':=')
        env[n.strip()]=eval(conv(e),env)
    if textwords:
        c=env['c']; env['Tj']=c*env['Ti']*c.inv(); env['Tk']=c*env['Tj']*c.inv()
    return env
def conv(e):
    e=e.strip()
    e=re.sub(r'\^\((-?\d+)\)',r'**(\1)',e)
    e=re.sub(r'\^(-?\d+)',r'**(\1)',e)
    # commutators (x,y)
    e=re.sub(r'\((\w+),(\w+)\)',r'comm(\1,\2)',e)
    return e
body=src.split('G := quo<F |')[1].split('>;')[0]
rels=[l.strip().rstrip(',') for l in body.split('\n') if l.strip() and not l.strip().startswith('//')]
print(len(rels))
def cyc(w):
    w=list(w)
    while w and w[0]==-w[-1]: w=w[1:-1]
    return tuple(w)
for tw in (False,True):
    env=build(tw)
    vals=[eval(conv(r),env).w for r in rels]
    triv=[i+1 for i,v in enumerate(vals) if v==()]
    S=set(v for v in vals if v)
    print('textwords' if tw else 'filewords','trivial:',triv,'distinct nontrivial',len(S))
    if not tw: fileS=S|set(W(v).inv().w for v in S)
    else:
        print(' text-word relators not literally among file relators:',[i+1 for i,v in enumerate(vals) if v and v not in fileS])
    # duplicates
    seen={}
    for i,v in enumerate(vals):
        if v: seen.setdefault(v,[]).append(i+1)
    print(' duplicates',[x for x in seen.values() if len(x)>1])
