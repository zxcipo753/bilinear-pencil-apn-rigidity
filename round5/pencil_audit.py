"""Independent classification by matrix subspaces, then second-difference images, including a kernel cover."""
from itertools import combinations,product
from pathlib import Path
import numpy as np
root=Path(__file__).resolve().parent
N=np.arange(8,dtype=np.int64)
maps=[]
for m in range(512):
    cols=tuple(m>>(3*j)&7 for j in range(3))
    maps.append(tuple((cols[0] if x&1 else 0)^(cols[1] if x&2 else 0)^(cols[2] if x&4 else 0) for x in range(8)))
gl=[v for v in maps if len(set(v))==8];good={i for i,v in enumerate(maps) if len({x^v[x] for x in range(8)})==8}
# Build admissible *unlabelled* linear subspaces. Each extension is normalized as a sorted point set.
spaces=[{(0,)}]
for r in range(3):
    nxt=set()
    for s in spaces[-1]:
        for v in good:
            if v not in s and all((z^v) in good for z in s):
                nxt.add(tuple(sorted((*s,*(z^v for z in s)))))
    spaces.append(nxt)
valid=inj=noCommon=0;remaining=set()
for r,level in enumerate(spaces):
    for s in level:
        for i,j,k in product(s,repeat=3):
            pencil=(0,i,j,i^j,k,i^k,j^k,i^j^k)
            if len(set(pencil))!=2**r:continue
            valid+=1;inj+=r==3
            right=[{b for b in range(1,8) if maps[pencil[b]][a]==0} for a in range(8)]
            if any(b in right[a] and a in right[b] for a in range(1,8) for b in range(1,8)):continue
            noCommon+=1
            if all(len(v)==1 for v in right[1:]):remaining.add(i|(j<<9)|(k<<18))
refs={int(l.split()[0]) for l in (root/'pencil_fibres.txt').read_text().splitlines()[1:]}
def table(z):
    cols=[(z>>(9*j))&511 for j in range(3)]
    return [maps[(cols[0] if x&1 else 0)^(cols[1] if x&2 else 0)^(cols[2] if x&4 else 0)] for x in range(8)]
def orbit(z):
    t=table(z);out=set()
    for T in gl:
        Ti=list(map(T.index,range(8)))
        out.add(sum(Ti[t[T[1<<i]][T[1<<j]]]<<(9*i+3*j) for i in range(3) for j in range(3)))
    return out
claimed=set()
for v in refs:
    o=orbit(v);assert len(o)==168 and not (claimed&o);claimed.update(o)
assert claimed==remaining and (valid,inj,noCommon,len(remaining))==(109824,45864,4704,2016)
print('admissible matrix subspaces by dimension',*[len(s) for s in spaces])
print('labelled',valid,'injective',inj,'no mutual zero',noCommon,'balanced right kernels',len(claimed),'disjoint diagonal GL orbits',len(refs),flush=True)
# Enumerate actual planes through a base point in each factor. A record is two binary masks of free offset positions
# plus independently evaluated bilinear right-hand sides. For checking all 4096 Q, use bitsets of matching offset tables.
nodes=(3,5,6,7)
def pmask(x,a,c):
    marks=0
    for point in (x,x^a,x^c,x^a^c):
        if point in nodes:marks^=1<<nodes.index(point)
    return marks
offset=np.arange(4096,dtype=np.uint16);satisf={}
for mask in range(16):
    value=np.zeros(4096,dtype=np.uint16)
    for j in range(4):
        if mask>>j&1:value^=(offset>>(3*j))&7
    for rhs in range(8):satisf[mask,rhs]=int.from_bytes(np.packbits(value==rhs,bitorder='little').tobytes(),'little')
all_offsets=(1<<4096)-1
entries={}
for label in sorted(refs):
    bmap=table(label);available={}
    for h,k in combinations(range(1,64),2):
        if k>h^k:continue
        a,b=divmod(h,8);c,d=divmod(k,8)
        r=bmap[a][d]^bmap[c][b];s=bmap[b][c]^bmap[d][a]
        mx,mn={},{}
        for i in range(8):mx[pmask(i,a,c)]=i;mn[pmask(i,b,d)]=i
        for m,x in mx.items():
            for n,y in mn.items():
                mask=satisf[m,r]&satisf[n,s]
                if mask and mask not in available:available[mask]=(h,k,x,y)
    live=all_offsets;ws=[]
    while live:
        mask=max(available,key=lambda m:(m&live).bit_count());assert mask&live
        ws.append(available[mask]);live&=~mask
    entries[label]=ws
    print('pencil',label,'all 4096 eliminated by',len(ws),'verified offset-plane records')
with (root/'pencil_witnesses.txt').open('w') as f:
    for label,ws in entries.items():print(label,*[h+(k<<6)+(x<<12)+(y<<15) for h,k,x,y in ws],file=f)
