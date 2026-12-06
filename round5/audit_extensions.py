"""Raw-field cross-checks for the projective quotient and the six-ray probe."""
from itertools import combinations
from pathlib import Path
import sys
sys.dont_write_bytecode=True
import numpy as np
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'round4'))
from audit_cubic import X,P,M,image,probes
K=[u for u in range(256) if P[16][u]==u];theta=next(u for u in range(256) if u not in K)
emb=np.array([K[j%16]^int(M[theta,K[j//16]]) for j in range(256)],dtype=np.uint8)
ku=np.argsort(emb)[X]%16;kv=np.argsort(emb)[X]//16
tr=lambda x:x^P[16][x]
# Directly interpolate Tr(p*T(x)^21+q*T(x)^76) at just the moments 21 and 76.
# First construct these moments for field-coordinate coefficient bases and composition by T.
# Vectorize over admissible two-column matrices and tabulate the orbit point as a pair of raw E elements.
a=np.repeat(X,256);b=np.tile(X,256)
valid=(a!=0)&(b!=0)&(P[16][M[b,P[254][a]]]!=M[b,P[254][a]])
a,b=a[valid],b[valid];assert len(a)==61200
def normalize(p,q):
    n=np.argsort(emb)[p].astype(np.uint32)+256*np.argsort(emb)[q].astype(np.uint32)
    leading=np.zeros(len(p),dtype=np.uint8)
    for j in range(4):
        z=((n>>(4*j))&15).astype(np.uint8)
        leading=np.where(leading==0,z,leading)
    f=P[254][np.array(K,dtype=np.uint8)[leading]]
    return (np.argsort(emb)[M[f,p]].astype(np.uint32)+256*np.argsort(emb)[M[f,q]].astype(np.uint32))
union=set()
for p,q,expected in [(1,0,17),(0,1,17),(1,1,255),(2,1,4080)]:
    r=np.zeros(len(a),dtype=np.uint8);t=r.copy()
    for x in range(1,256):
        y=M[a,K[ku[x]]]^M[b,K[kv[x]]]
        C=tr(M[p,P[21][y]]^M[q,P[76][y]])
        r^=M[C,P[234][x]];t^=M[C,P[179][x]]
    orbit=set()
    for _ in range(4):
        orbit.update(normalize(r,t).tolist());r=P[2][r];t=P[2][t]
    assert len(orbit)==expected and not orbit&union
    union.update(orbit);print('trace cubic',p,q,'projective orbit',len(orbit),flush=True)
assert len(union)==4369

J=[11,26,41,56,131,146,161,176]
sets={int(z[0]):list(map(int,z[3:])) for l in (root/'six_cores.txt').read_text().splitlines() if (z:=l.split())}
count=0;total=0
for line in (root/'six_xor.txt').read_text().splitlines():
    r,*dirs=map(int,line.split());co=sets.pop(r);lut=np.zeros(256,dtype=np.uint8)
    for e,c in zip(J,co):lut^=M[c,P[e]]
    rays=[k^theta for k in K]+[1]
    zero=sum(1<<i for i,v in enumerate(rays) if not lut[v]);assert zero==r
    clean=[int(lut[v]) for v in rays if lut[v]]
    assert len({int(P[15][v]) for v in clean})==11
    ok=np.zeros(821,dtype=np.uint8);assert len(set(dirs))==len(dirs)
    for w in dirs:
        a,b=divmod(w,256);S=image(lut,a,b);assert len(S)==64
        ok^=np.isin(probes[:,0]^probes[:,a]^probes[:,b]^probes[:,a^b],S).astype(np.uint8)
    assert np.all(ok==1);count+=1;total+=len(dirs)
assert not sets
print('six-ray rank-two J-only cubic representatives',count,'complete truth-table plane checks',total)
