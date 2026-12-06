"""Recompute the projective scalar-septic orbits and trace-line minima from all four-bit input matrices."""
from pathlib import Path
from functools import lru_cache
import sys
sys.dont_write_bytecode=True
import numpy as np
from rankone_burnside import M,P,K,Kidx,invemb,emb,rays,km,sc,X,Karr
here=Path(__file__).resolve().parent;sub=here/'rankone/z4-5'
J=[11,26,41,56,131,146,161,176]
a,b=np.nonzero(np.ones((256,256),dtype=bool));a=a.astype(np.uint8);b=b.astype(np.uint8)
normal=np.array([next((int(x>>(4*j)&15) for j in range(4) if x>>(4*j)&15),0) for x in range(65536)],dtype=np.uint8)
invs=np.array([0]+[Kidx[int(P[254,k])] for k in K[1:]],dtype=np.uint8)
# The two columns of a 2x2 K-matrix are stored as field elements.
ac,bc=invemb[a],invemb[b];ok=(normal[ac.astype(np.uint16)+256*bc.astype(np.uint16)]==1)&(km[ac%16,bc//16]!=km[ac//16,bc%16])
a,b=a[ok],b[ok];n=len(a);assert n==4080
u=Karr[invemb[rays]%16];v=Karr[invemb[rays]//16]
trans=np.array([M[a[:,None],P[1<<f,u]]^M[b[:,None],P[1<<f,v]] for f in range(4)])
points=np.arange(65536,dtype=np.uint32)
norm=sc[invs[normal],points]
lines=points[(points!=0)&(norm==points)]
assert len(lines)==4369
@lru_cache(None)
def action(f,i,t):
    i=int(i);ta=int(M[K[t],a[i]]);tb=int(M[K[t],b[i]])
    x=int(P[1<<f,2]);y=int(P[16,x])
    h=int(M[tb^M[ta,y],P[254,x^y]]);j=h^ta
    det=int(M[h,P[16,h]]^M[j,P[16,j]]);inv=1 if f==0 else 1<<(8-f)
    cols=[]
    for digit in range(16):
        z=emb[1<<(digit%8)]
        e,m=(4,det) if digit<8 else (8,P[4,det])
        c=M[M[m,z],P[e,h]]^P[16,M[M[m,z],P[e,j]]]
        cols.append(int(invemb[P[inv,c]])<<(0 if digit<8 else 8))
    ops=np.zeros(65536,dtype=np.uint16)
    for bit,col in enumerate(cols):
        row=1<<bit;ops[row:row*2]=ops[:row]^col
    return norm[ops[lines]].astype(np.uint16)
shapes=set();tot=[0]*8;forms=[0]*8
for line in (here/'rankone/forms.tsv').read_text().splitlines():
    tag,z,orb,st,count,*cf=map(int,line.split())
    if z not in (4,5):continue
    H=np.bitwise_xor.reduce(M[np.array(cf,dtype=np.uint8)[:,None],P[J]],axis=0)
    assert np.all(P[16,H]==H) and np.count_nonzero(~H[rays].astype(bool))==z
    values=H[rays[:8]];pivot=np.flatnonzero(values)[0]
    minimum=None;stabs=[];canon=lines.copy()
    for f in range(4):
        inv=1 if not f else 1<<(8-f)
        vals=P[inv,H[trans[f,:,:8]]];at=vals[np.arange(n),np.argmax(vals!=0,axis=1)]
        normvals=M[P[254,at[:,None]],vals]
        codes=np.zeros(n,dtype=np.uint64)
        for i in range(8):codes=codes*16+np.array(invemb[normvals[:,i]],dtype=np.uint64)
        m=int(min(codes));minimum=m if minimum is None else min(minimum,m)
        same=(vals[:,pivot]!=0)&np.all(M[values[pivot],vals]==M[vals[:,pivot,None],values],axis=1)
        for i in np.flatnonzero(same):stabs.append((f,int(i)))
    assert minimum not in shapes and 15*len(stabs)==st and st*orb==244800;shapes.add(minimum)
    for f,i in stabs:
        for t in range(1,16):
            canon=np.minimum(canon,action(f,i,t))
    expected=np.array(lines[canon==lines],dtype=np.uint32)
    got=np.fromfile(sub/f'orbits-{tag}.bin',dtype='<u4')
    assert np.array_equal(got,expected<<16) and len(expected)==count
    tot[z]+=len(expected);forms[z]+=1
print('four rays',forms[4],tot[4],'five rays',forms[5],tot[5],'distinct septic orbit minima',len(shapes),'distinct trace actions derived',action.cache_info().currsize)
