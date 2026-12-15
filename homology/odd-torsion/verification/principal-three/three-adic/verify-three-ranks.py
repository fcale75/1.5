from pathlib import Path
def rank(rows):
    piv={}
    for row in rows:
        a=int(row.translate(bytes.maketrans(b'012',b'010')),2)
        b=int(row.translate(bytes.maketrans(b'012',b'001')),2)
        while a or b:
            j=(a|b).bit_length()-1
            if j not in piv:
                piv[j]=(a,b) if a>>j&1 else (b,a)
                break
            c,d=piv[j]
            if a>>j&1:c,d=d,c
            za=~(a|b);zc=~(c|d)
            a,b=(a&zc)|(za&c)|(b&d),(b&zc)|(za&d)|(a&c)
    return len(piv)
for n in ['ab-three','ab-mixed','power-mixed']:
    rows=Path(n+'-rows.txt').read_bytes().splitlines()
    r0=rank(rows[:28]);r=rank(rows[28:])
    print(n,'variables',len(rows[0]),'split solutions',r0,'equation rank',r,flush=True)
    assert r0==28 and r+r0==len(rows[0])
