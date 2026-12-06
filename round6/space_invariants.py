"""Separate reference matrix spaces by conjugacy invariants of ordered matrix pairs."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
p=Path(__file__).resolve().parent;data=p/'pencil'
def app(m,x):return xor([(m>>(4*j))&15 for j in range(4) if x>>j&1])
def xor(xs):
    s=0
    for x in xs:s^=x
    return s
@lru_cache(None)
def mul(a,b):return sum(app(a,(b>>(4*j))&15)<<(4*j) for j in range(4))
@lru_cache(None)
def rank(a):return len({app(a,x) for x in range(16)}).bit_length()-1
def trace(a):return ((a&0x8421).bit_count()%2)
def closure(bs):
    v=[0]
    for b in bs:v+=list(x^b for x in v)
    return sorted(v)
def signature(x,y):
    X=mul(x,x);Y=mul(y,y);a=mul(x,y);b=mul(y,x)
    return (rank(x),rank(y),rank(x^y),rank(X),rank(Y),rank(a),rank(b),rank(a^b),
            trace(a),rank(a^x),rank(b^y),rank(X^y),rank(Y^x),rank(mul(a,x)),rank(mul(a,y)),
            rank(X^Y),trace(mul(X,y)),trace(mul(Y,x)))
spaces=[]
for l in (data/'classes.txt').read_text().splitlines():
    r,*parts=l.split();r=int(r);W=closure(list(map(int,parts[:r])))
    w=sum(W[1<<i]<<(16*i) for i in range(r));spaces.append((w,r,W))
groups={}
for x,r,W in spaces:
    s=tuple(sorted(Counter(signature(a,b) for a in W for b in W).items()))
    groups.setdefault(s,[]).append(x)
print('pair-signature classes',len(groups),'coincidence sizes',Counter(map(len,groups.values())))
# A canonical numerical fingerprint uses finite sums of monomials of rank statistics.
def invariant(W,mix):
    return sum(pow(3+sum(u*v for u,v in zip(signature(a,b),mix)),3,65521) for a in W for b in W)
weights=(1,7,19,31,43,53,61,73,83,97,107,127,137,149,163,179,191,211)
vals=[(k,r,invariant(W,weights)) for k,r,W in spaces]
print('fingerprint bins',len(set((r,v) for _,r,v in vals)))
for group in groups.values():
    if len(group)>1:print('coincident',*group)
(data/'invariants.tsv').write_text('\n'.join(f'{k} {r} {v}' for k,r,v in vals)+'\n')
def cap(a,b):
    return sum(app(a,i)==app(b,i)==0 for i in range(16))
def transpose(a):return sum(((a>>(4*i+j))&1)<<(4*j+i) for i in range(4) for j in range(4))
def marks(W):
    return [Counter((rank(x),rank(y),rank(x^y),cap(x,y),cap(transpose(x),transpose(y))) for x in W for y in W),
            Counter((rank(a),rank(b),rank(c),rank(a^b^c),rank(mul(mul(a,b),c)),trace(mul(mul(a,b),c)),rank(mul(a,b)^c)) for a in W for b in W for c in W)]
twins=[W for k,r,W in spaces if k in (87746921373260,162471574906398)]
u,v=map(marks,twins)
for i in range(2):
    print('signature',i,'distinct',u[i]!=v[i],'first distinguishing key',next(((k,u[i][k],v[i][k]) for k in sorted(set(u[i])|set(v[i])) if u[i][k]!=v[i][k]),None))
