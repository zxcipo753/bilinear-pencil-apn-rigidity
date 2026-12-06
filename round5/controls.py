"""Dillon positive control, affine-row counterexample, and sign identities from the actual matrices."""
from collections import Counter
from itertools import product
import numpy as np

def mul(a,b):
    z=0
    while b:
        if b&1:z^=a
        a=(a<<1)^(11 if a&4 else 0);b>>=1
    return z
def power(x,d):
    y=1
    for _ in range(d):y=mul(y,x)
    return y
q=8;els=list(range(q))
T=lambda x:mul(2,x)
inv=lambda y:next(x for x in els if T(x)==y)
S=lambda x:T(x)^inv(x)
P=lambda x:power(x,6)
def opened(row):
    f=[None]*64
    for x,y in product(els,repeat=2):f[8*row(x,y)+x]=8*row(y,x)+y
    assert len(set(f))==64
    return max(max(Counter(f[i]^f[i^a] for i in range(64)).values()) for a in range(1,64))
d=opened(lambda x,y:P(y^T(x))^P(x));assert d==2
def ac(f):return [sum(f[x]*f[x^a] for x in els) for a in els]
ok=0
for mask in range(1,8):
    f=[(-1)**((mask&P(x)).bit_count()%2) for x in els];g=f
    H=np.array([[f[T(v)^S(s)]*g[v^s] for v in els] for s in els])
    assert np.array_equal(H@H.T,8*np.eye(8)) and np.array_equal(H.T@H,8*np.eye(8))
    a,b=ac(f),ac(g)
    for t in els[1:]:
        assert a[T(t)]*b[t]==a[S(t)]*b[t]==0
        ok+=2
    for U in [T,S]:
        for shift,r in product(els,repeat=2):
            maskq=[f[U(x)^shift]*((-1)**((r&x).bit_count()%2)) for x in els]
            assert maskq!=g and [-v for v in maskq]!=g
row=lambda x,y:P(y^T(x))^P(T(x))
print('Dillon open delta',d,'row/column signed product controls',ok,'all mask-translate/affine matches absent')
print('aligned Q=P(Tx) open delta',opened(row))
# Check double-difference criterion at every base and every distinct two-plane for a nonsymmetric pencil.
p=108721476
def B(x,y):
    return sumxor(((p>>(9*j+3*k))&7) for j in range(3) for k in range(3) if (x>>j)&(y>>k)&1)
def sumxor(xs):
    z=0
    for x in xs:z^=x
    return z
Q=[0,1,3,6,5,7,4,0]
def F(s):
    x,y=divmod(s,8);return 8*(y^B(x,y)^Q[x])+(x^B(y,x)^Q[y])
def dd(x,a,c):return Q[x]^Q[x^a]^Q[x^c]^Q[x^a^c]
f=list(map(F,range(64)));n=0
for h in range(1,64):
    for k in range(h+1,64):
        if (h^k)<=k:continue
        a,b=divmod(h,8);c,d=divmod(k,8)
        r=B(a,d)^B(c,b);s=B(b,c)^B(d,a)
        for x,y in product(els,repeat=2):
            v=8*x+y
            pred=8*(dd(x,a,c)^r)+(dd(y,b,d)^s)
            assert f[v]^f[v^h]^f[v^k]^f[v^h^k]==pred;n+=1
print('nonsymmetric pencil all mixed identities',n)
