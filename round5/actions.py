"""The action fixing a seven-ray form, in trace coordinates for its two output rows."""
from pathlib import Path
import numpy as np

ROOT=Path(__file__).resolve().parent
def product(a,b):
    r=0
    while b:
        if b&1:r^=a
        a=(a<<1)^(283 if a>=128 else 0);b//=2
    return r
M=np.array([[product(a,b) for b in range(256)] for a in range(256)],dtype=np.uint8)
X=np.arange(256,dtype=np.uint8)
P=np.empty((256,256),dtype=np.uint8);P[0]=1
for e in range(1,256):P[e]=M[P[e-1],X]
K=list(map(int,np.flatnonzero(P[16]==X)))
theta=next(x for x in range(256) if x not in K)
Kidx={v:i for i,v in enumerate(K)}
assert all(K[i^j]==K[i]^K[j] for i in range(16) for j in range(16))
emb=np.array([K[a%16]^int(M[theta,K[a//16]]) for a in range(256)],dtype=np.uint8)
invemb=np.argsort(emb).astype(np.uint8)
rays=np.array([v^theta for v in K]+[1],dtype=np.uint8)
J=[11,26,41,56,131,146,161,176]
shapes=[127,319,367,415,871]
def form(shape):
    A=np.array([[P[j,v] for j in J] for i,v in enumerate(rays) if shape>>i&1])
    pivot=[];r=0
    for j in range(8):
        if r==7:break
        k=next((i for i in range(r,7) if A[i,j]),None)
        if k is None:continue
        A[[r,k]]=A[[k,r]]
        A[r]=M[A[r],P[254,A[r,j]]]
        for i in range(7):
            if i!=r:A[i]^=M[A[i,j],A[r]]
        pivot.append(j);r+=1
    assert r==7
    free=next(i for i in range(8) if i not in pivot)
    c=np.zeros(8,dtype=np.uint8);c[free]=1
    for i,j in enumerate(pivot):c[j]=A[i,free]
    H=np.bitwise_xor.reduce(M[c[:,None],P[J]],axis=0)
    v=next(int(y) for y in H if y)
    c=M[c,P[254,v]];H=M[H,P[254,v]]
    assert np.all(P[16,H]==H)
    return c,H
def main():
    h=np.repeat(X,256);j=np.tile(X,256)
    D=M[h,P[16,h]]^M[j,P[16,j]]
    h,j,D=h[D!=0],j[D!=0],D[D!=0]
    table=[]
    for shape in shapes:
        coeff,H=form(shape)
        v=int(np.flatnonzero(H==1)[0])
        ops=set();raw=0
        for i in range(4):
            inv=1 if i==0 else 1<<(8-i)
            rv=P[1<<i,rays]
            good=np.ones(len(h),dtype=bool)
            for no,x in enumerate(rv):
                w=M[h,x]^M[j,P[16,x]]
                good&=(H[w]==0)==bool(shape>>no&1)
            h1,j1,D1=h[good],j[good],D[good]
            raw+=len(h1)
            t=P[1<<i,v]
            alpha=P[inv,H[M[h1,t]^M[j1,P[16,t]]]]
            factor=P[254,alpha]
            assert np.all(alpha)
            # Equality for every input checks the actual form as well as its zero set.
            for z in range(256):
                t=P[1<<i,z]
                assert np.all(M[factor,P[inv,H[M[h1,t]^M[j1,P[16,t]]]]]==H[z])
            bcols=[]
            for bit in range(16):
                e=4 if bit<8 else 8
                det=D1 if bit<8 else P[4,D1]
                c=emb[1<<(bit%8)]
                cp=M[M[c,det],P[e,h1]]^P[16,M[M[c,det],P[e,j1]]]
                val=invemb[M[factor,P[inv,cp]]].astype(np.uint32)
                bcols.append(val if bit<8 else val<<8)
            ops.update(map(tuple,np.array(bcols).T.tolist()))
        print('shape',shape,'stabilizing input maps',raw,'effective actions',len(ops),'output pointwise stabilizer 240')
        table.append((shape,coeff,sorted(ops)))
    with (ROOT/'actions.txt').open('w') as f:
        print(*[Kidx[int(M[a,b])] for a in K for b in K],file=f)
        for shape,c,ops in table:
            print(shape,len(ops),*map(int,c),file=f)
            for z in ops:print(*z,file=f)
if __name__=='__main__':main()
