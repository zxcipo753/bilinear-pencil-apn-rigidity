"""Independent truth-table audit, including an exhaustive permutation-moment branch."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import random
import numpy as np

base=Path(__file__).resolve().parent
def fieldprod(x,y):
    p=0
    for j in range(8):
        if y>>j&1:p^=x<<j
    for j in range(14,7,-1):
        if p>>j&1:p^=283<<(j-8)
    return p
M=np.array([[fieldprod(x,y) for y in range(256)] for x in range(256)],dtype=np.uint8)
X=np.arange(256,dtype=np.uint8)
P=[np.ones(256,dtype=np.uint8)]
for _ in range(255):P.append(M[P[-1],X])
E=[e for e in range(1,256) if e%5==1 and e.bit_count()==2]
D=[e for e in range(1,256) if e%5==1 and e.bit_count()==3]
lo=[M[1<<i,P[e]] for e in E for i in range(8)]
probes=np.array([np.zeros(256,dtype=np.uint8)]+lo+[a^b for a,b in combinations(lo,2)])
assert probes.shape==(821,256)
def image(lut,a,b):
    return np.unique(lut^lut[X^a]^lut[X^b]^lut[X^a^b])
def read(name):
    return (base/name).read_text().splitlines()
def orbit_audit():
    ledger={}
    for line in read('cubic_ledger.txt')[1:]:
        e,f,j,g,covered,phase,rank,seen,n=line.split()
        ledger[int(e),int(f),int(j)]=(int(covered),phase,int(n))
    expected=set()
    for e in D:
        expected.add((e,0,0))
        for f in D:
            if f<=e:continue
            images=set()
            ratios=M[P[f][1:],P[254][P[e][1:]]]
            for (ee,ff,j),(mass,_,_) in ledger.items():
                if (e,f)!=(ee,ff):continue
                u=int(P[j][3]);newset=set()
                for _ in range(8):
                    newset.update(M[u,ratios].tolist());u=int(M[u,u])
                assert images.isdisjoint(newset) and len(newset)*255==mass
                images.update(newset);expected.add((e,f,j))
            assert images==set(range(1,256))
    assert set(ledger)==expected
    return ledger
def xor_audit(ledger,extra=None):
    src=read('cubic_xor_certificates.txt') if extra is None else read('block_xor_certificates.txt')
    by_plane={};visited=set(); nw=0
    for line in src:
        numbers=list(map(int,line.split()))
        if extra is None:
            e,f,j=numbers[:3];key=(e,f,j);ws=numbers[3:]
            assert ledger[key][1]=='xor' and len(ws)==ledger[key][2]
            lut=P[e]^(M[P[j][3],P[f]] if f else 0)
        else:
            key=numbers[0];ws=numbers[1:]; lut=extra[key]
        assert key not in visited and len(ws)==len(set(ws))
        visited.add(key);valid=np.zeros(821,dtype=np.uint8)
        for ab in ws:
            a,b=divmod(ab,256)
            assert a and b and a!=b
            if ab not in by_plane:
                by_plane[ab]=probes[:,0]^probes[:,a]^probes[:,b]^probes[:,a^b]
            bad=image(lut,a,b)
            assert len(bad)==64
            table=np.zeros(256,dtype=np.uint8);table[bad]=1
            valid^=table[by_plane[ab]]
        assert np.all(valid==1)
        nw+=len(ws)
    if extra is None:assert visited=={k for k,v in ledger.items() if v[1]=='xor'}
    else:assert visited==set(extra)
    return len(visited),nw
def triple_signature(lut):
    return sum((int(np.count_nonzero((lut&m)==m))%2)<<i for i,m in enumerate(masks))
masks=[sum(1<<b for b in inds) for inds in combinations(range(8),3)]
def exceptional():
    C=P[21];s0=triple_signature(C)
    sig=[[triple_signature(C^M[c,P[e]])^s0 for c in range(256)] for e in E]
    assert all(not any(v) for v in sig[2:])
    lookup={v:b for b,v in enumerate(sig[1])}
    assert len(lookup)==256
    partner=[lookup[v^s0] for v in sig[0]]
    S=[0]; covered={0}
    for s in range(1,256):
        if s not in covered:
            S.append(s);covered.update(M[s,M[P[136][1:],P[254][P[21][1:]]]].tolist())
    assert len(S)==6 and len(covered)==256
    planes=[(a,b) for a in range(1,256) for b in range(a+1,256) if b<a^b]
    assert len(planes)==10795
    random.Random(881).shuffle(planes)
    data=[]
    for a,b in planes:
        bad=np.zeros(256,dtype=bool);bad[image(C,a,b)]=True
        ks=[int(P[d][a]^P[d][b]^P[d][a^b]) for d in E]
        data.append((bad,ks))
    seed=np.arange(65536,dtype=np.int32)
    grid66=seed//256;grid96=seed%256
    for s in S:
        max_rows=0;count=0
        for a,b in enumerate(partner):
            v,w=grid66,grid96
            for i,(bad,(k6,k36,k66,k96,k136)) in enumerate(data,1):
                d=M[a,k6]^M[b,k36]^M[s,k136]^M[k66,v]^M[k96,w]
                ok=~bad[d];v=v[ok];w=w[ok]
                if len(v)==0:break
            max_rows=max(max_rows,i);count+=len(v)
        print('x21 separate sweep c136',s,'tested',len(seed)*256,'survivors',count,'max planes',max_rows,flush=True)
        assert count==0
def degenerate(ledger):
    hist=Counter()
    for (e,f,j),(_,mode,_) in ledger.items():
        if mode!='pending':continue
        lut=P[e]^(M[P[j][3],P[f]] if f else 0)
        if e in (21,81) and (not f or f in (21,81)):
            out=M[P[j][3],P[16]]^X if f else X
            if len(np.unique(out))==256: hist['invertible conjugate of x21']+=1;continue
        rank=len(np.unique(lut))
        masks0=[s for s in range(1,256) if all((int(y)&s).bit_count()%2==0 for y in set(lut.tolist()))]
        assert masks0 and rank<=16
        hist['has degree at most two component']+=1
    return dict(hist)
if __name__=='__main__':
    ledger=orbit_audit()
    print('independent raw cubic support and scalar orbits',len(ledger),sum(v[0] for v in ledger.values()),flush=True)
    print('quadratic indicator certificates and checked planes',xor_audit(ledger),flush=True)
    print('exceptional classification',degenerate(ledger),flush=True)
    exceptional()
