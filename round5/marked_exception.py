"""Test the unsieved six-ray core by adding necessary cubic permutation moments to the XOR system."""
from itertools import combinations
from pathlib import Path
import numpy as np
from kernel_replay import planes,root,J,P,M,X,probes,image,emb
sub=root/'marked_six'
s=12770;z=0x910000;cs=next(list(map(int,l.split()[4:])) for l in (sub/'shapes.txt').read_text().splitlines() if l.startswith(str(s)+' '))
p=int(emb[(z>>16)&255]);terms=list(zip(J,cs))+[(21,int(M[2,p])),(81,int(M[2,P[16][p]]))]
lut=np.bitwise_xor.reduce(np.array([M[c,P[e]] for e,c in terms]),axis=0)
y=lut^probes
freq=np.unpackbits(y[:,:,None],bitorder='little',axis=2)
triples=list(combinations(range(8),3));rows=[];lit=[];pivs={}
one=(1<<821)-1
def add(t,lab):
    i=len(rows);rows.append(t);lit.append(lab);src=1<<i
    while t:
        j=t.bit_length()-1
        if j not in pivs:pivs[j]=(t,src);break
        v,w=pivs[j];t^=v;src^=w
    while1=one;proof=0
    while while1:
        k=while1.bit_length()-1
        if k not in pivs:return None
        v,w=pivs[k];while1^=v;proof^=w
    return [lit[k] for k in range(len(lit)) if proof>>k&1]
def code(mask):
    return int.from_bytes(np.packbits(mask,bitorder='little').tobytes(),'little')
probesZ=[0]+[1<<j for j in range(40)]+[(1<<i)|(1<<j) for i,j in combinations(range(40),2)]
variables=[one]+[sum(((n>>j)&1)<<k for k,n in enumerate(probesZ)) for j in range(40)]
rank={}
for i,(a,b,c) in enumerate(triples):
    moment=code((freq[:,:,a]*freq[:,:,b]*freq[:,:,c]).sum(axis=1)%2)
    u=moment
    while u:
        j=u.bit_length()-1
        if j not in rank:rank[j]=u;break
        u^=rank[j]
    if not u:continue
    for j,v in enumerate(variables):
        proof=add(moment&v,('M',i,j))
        if proof:break
    if proof:break
else:proof=None
print('independent triple moments',len(rank),'pivots after moment multiples',len(pivs))
if not proof:
 for w in planes:
    a,b=divmod(w,256)
    vals=image(lut,a,b)
    if len(vals)!=64:continue
    row=code(np.isin(probes[:,0]^probes[:,a]^probes[:,b]^probes[:,a^b],vals))
    proof=add(row,('W',w))
    if proof:break
print('pivots',len(pivs),'identity length',len(proof or []),'terms',terms,flush=True)
if proof:
 with (sub/'exception_witness.txt').open('w') as f:
    for t in proof:print(*t,file=f)
