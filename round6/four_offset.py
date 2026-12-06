"""Recover a cubic 4-bit APN offset by an invertible graph shear of the Gold map."""
from itertools import product
def mult(x,y):
    p=0
    while y:
        if y&1:p^=x
        x=(x<<1)^(19 if x&8 else 0);y>>=1
    return p
def anf(f):
    f=f[:]
    for j in range(4):
        for x in range(16):
            if x>>j&1:f[x]^=f[x^(1<<j)]
    return f
def test(f):
    rows=[];diff=[]
    for a in range(1,16):
        S={f[x]^f[x^a] for x in range(16)};assert len(S)==8
        diff.append(S);rows.append([y for y in range(1,16) if not S & {v^y for v in S}])
    return rows
q=[mult(mult(x,x),x) for x in range(16)]
# A random linear coordinate change of the input projection of the graph gives
# a representative as soon as polynomial degree three appears.
import random
r=random.Random(480)
for _ in range(120000):
    cols=[r.randrange(16) for j in range(4)]
    def L(v):
        t=0
        for j in range(4):
            if v>>j&1:t^=cols[j]
        return t
    h=[x^L(q[x]) for x in range(16)]
    if len(set(h))<16:continue
    c=[q[h.index(x)] for x in range(16)]
    if max(i.bit_count() for i,co in enumerate(anf(c)) if co)==3:break
else:raise RuntimeError('no cubic shear')
for name,f in [('quadratic',q),('cubic',c)]:
    print(name,*f)
    print('ANF',*anf(f))
    rows=test(f);print('antitranslate sizes',*(len(s) for s in rows))
    print('anti sets',rows)
