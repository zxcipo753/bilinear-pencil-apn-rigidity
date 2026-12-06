"""Enumerate F16-linear input/output orbits of the four-exponent cubic sector."""
from collections import Counter
from itertools import product
from pathlib import Path

def mul(a,b):
    v=0
    while b:
        if b&1:v^=a
        b>>=1;a=(a<<1)^(283 if a>=128 else 0)
    return v
M=[bytes(mul(a,b) for b in range(256)) for a in range(256)]
def pw(a,n):
    t=1
    while n:
        if n&1:t=M[t][a]
        a=M[a][a];n//=2
    return t
P16=bytes(pw(a,16) for a in range(256))
K=[a for a in range(256) if P16[a]==a]
theta=next(x for x in range(256) if x not in K)
inv=[pw(i,254) for i in range(256)]
eps=pw(3,17)
def lin(s,t):
    b=M[t^M[s][theta]][inv[theta^P16[theta]]]
    return s^b,b
def apply(co,v):
    a,b=co
    return M[a][v]^M[b][P16[v]]
exps=(21,81,76,196)
def pairs(cols):
    return lin(cols[0],cols[1])+lin(cols[2],cols[3])
def cols(co):
    return tuple(z for a,b in (co[:2],co[2:]) for z in (a^b,M[a][theta]^M[b][P16[theta]]))
def compress(v):
    return sum(n<<(8*i) for i,n in enumerate(v))
def unpack(x):
    return tuple((x>>(8*i))&255 for i in range(4))
def column_basis(a,b):
    c,d=lin(a,b)
    det=M[c][P16[c]]^M[d][P16[d]]
    if det==0: return None
    return M[inv[det]][P16[c]],M[inv[det]][d]
maps={}
def canon(v):
    a=next((n for n in v if n),0)
    for b in v:
        if not b or M[b][inv[a]] in K: continue
        key=(a,b)
        if key not in maps:
            it=column_basis(a,b)
            assert it and apply(it,a)==1 and apply(it,b)==theta
            maps[key]=bytes(apply(it,z) for z in range(256))
        tab=maps[key]
        return compress(tuple(tab[n] for n in v))
    return None
def trans_co(co,action):
    out=[0]*4
    for d,coef in zip(exps,co):
        powers=[1<<j for j in range(8) if d&(1<<j)]
        for choices in product((0,1),repeat=3):
            v=coef;e=0
            for bit,i in zip(powers,choices):
                e+=(16 if i else 1)*bit
                v=M[v][pw(action[i],bit)]
            e=1+(e-1)%255
            if e.bit_count()==3:
                assert e in exps
                out[exps.index(e)]^=v
            else:
                assert e%5==1 and e.bit_count()<=2
    return out
def gen_tables(action):
    return [[compress(cols(trans_co(pairs(tuple(x if j==i else 0 for j in range(4))),action)))
             for x in range(256)] for i in range(4)]
def allcanonical():
    for p in range(3):
        for q in range(p+1,4):
            sets=[([0] if j<p else [1] if j==p else K if j<q else [theta] if j==q else range(256)) for j in range(4)]
            for seq in product(*sets):yield compress(seq)
def run():
    generators=[lin(theta,1),lin(1,1^theta),lin(eps,theta)]
    maps0=[gen_tables(t) for t in generators]
    left=set(allcanonical());assert len(left)==70161
    roots=[];orbit_of={}
    while left:
        root=min(left);left.remove(root);stack=[root]
        while stack:
            u=stack.pop();orbit_of[u]=root
            a,b,c,d=unpack(u)
            for g in maps0:
                v=canon(unpack(g[0][a]^g[1][b]^g[2][c]^g[3][d]))
                assert v is not None
                if v in left:
                    left.remove(v);stack.append(v)
        roots.append(root)
    sizes=Counter(orbit_of.values());sparse=Counter()
    for i in range(4):
        for j in range(i,4):
            for b in (range(1,256) if i!=j else (1,)):
                co=[0]*4;co[i]=1;co[j]=b
                v=canon(cols(co))
                if v is not None:sparse[orbit_of[v]]+=1
    rootdir=Path(__file__).resolve().parent
    with (rootdir/'block_orbits.txt').open('w') as f:
        print('canonical size sparse a21 a81 a76 a196',file=f)
        for r in roots:print(r,sizes[r],sparse[r],*pairs(unpack(r)),file=f)
    print('rank two output-normalized',len(orbit_of),'input orbits',len(roots),'represented by sparse',len(sparse),'size histogram',sorted(Counter(sizes.values()).items()))
if __name__=='__main__':run()
