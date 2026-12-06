"""Burnside on projective binary septics, and on trace lines with a quotient coset."""
from pathlib import Path
from collections import Counter,deque
from math import comb
import sys
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'round5'))
from actions import M,P,K,Kidx,X,invemb,emb,rays,np
from six_orbits import sc,km
D=root/'rankone'
Karr=np.array(K,dtype=np.uint8); arr=np.arange(65536,dtype=np.uint32)
frob=np.array([[Kidx[int(P[1<<f,k])] for k in K] for f in range(4)],dtype=np.uint32)
def nibb(z):return [(z>>(4*j))&15 for j in range(4)]
def compose(f,A,g,B):
    a,b,c,d=nibb(A);u,v,w,x=[frob[f,z] for z in nibb(B)]
    return ((km[a,u]^km[c,v]).astype(np.uint32)|((km[b,u]^km[d,v]).astype(np.uint32)<<4)|
       ((km[a,w]^km[c,x]).astype(np.uint32)<<8)|((km[b,w]^km[d,x]).astype(np.uint32)<<12))
def conjugacy():
    a,b,c,d=nibb(arr);gl=arr[km[a,d]!=km[b,c]]
    mats=np.tile(gl,4)
    prim=next(j for j in range(2,16) if int(P[3,K[j]])!=1 and int(P[5,K[j]])!=1)
    gs=[(0,0x0110),(0,0x1101),(0,0x1000+prim),(1,0x1001)]
    indexed=np.full(4*65536,-1,dtype=np.int32)
    ids=np.concatenate([gl+(i<<16) for i in range(4)]);indexed[ids]=np.arange(len(ids))
    trans=[]
    for f,A in gs:
        B=int(gl[np.flatnonzero(compose(f,A,(-f)%4,gl)==0x1001)[0]])
        perm=[]
        for i in range(4):
            C=compose(f,A,i,gl);res=compose((f+i)%4,C,(-f)%4,B)
            perm.extend(indexed[res+(i<<16)].tolist())
        assert min(perm)>=0;trans.append(perm)
    seen=bytearray(len(ids));ret=[]
    for i in range(len(ids)):
        if seen[i]:continue
        q=[i];seen[i]=1
        for x in q:
            for t in trans:
                y=t[x]
                if not seen[y]:seen[y]=1;q.append(y)
        ret.append((int(ids[i]),len(q)))
    assert sum(n for c,n in ret)==244800
    return ret
def echelon(cols):
    piv={};null=[]
    for i,v in enumerate(cols):
        z=int(v);c=1<<i
        while z and z.bit_length() in piv:
            v,w=piv[z.bit_length()];z^=v;c^=w
        if z:piv[z.bit_length()]=(z,c)
        else:null.append(c)
    return piv,null
def recover(piv,y):
    z=0
    while y:v,w=piv[y.bit_length()];y^=v;z^=w
    return z
def vector(y):
    return sum(Kidx[int(z)]<<(4*i) for i,z in enumerate(y))
def mono(x,d):
    return np.ones_like(x) if d==0 else P[d,x]
u=Karr[invemb[X]%16];v=Karr[invemb[X]//16]
Jtab=np.array([M[K[1<<k],P[8,M[mono(u,7-j),mono(v,j)]]] for j in range(8) for k in range(4)])
values=[vector(w[rays]) for w in Jtab];jpiv,_=echelon(values)
assert len(jpiv)==32
Ttab=[]
for e in (21,76):
    for i in range(8):
        z=M[emb[1<<i],P[e]];Ttab.append(z^P[16,z])
Ttab=np.array(Ttab)
def op(code):
    f=code>>16;a,b,c,d=nibb(code)
    U=frob[f,invemb[X]%16];V=frob[f,invemb[X]//16]
    inp=emb[(km[a,U]^km[c,V])|((km[b,U]^km[d,V])<<4)]
    inv=1 if f==0 else 1<<(8-f)
    j=[recover(jpiv,vector(w)) for w in P[inv,Jtab[:,inp[rays]]]]
    s=[]
    for w in P[inv,Ttab[:,inp]]:
        s.append(int(invemb[np.bitwise_xor.reduce(M[w,P[234]])])|(int(invemb[np.bitwise_xor.reduce(M[w,P[179]])])<<8))
    return j,s
def scale(co,k):return sum(int(km[(co>>(4*j))&15,k])<<(4*j) for j in range(8))
def summap(cols,x):
    v=0
    while x:
        b=x&-x;v^=cols[b.bit_length()-1];x^=b
    return v
def rootcounts(basis):
    t=len(basis)
    if not t:return [0]*8
    if t==32:
        return [sum((-1)**(i-z)*comb(i,z)*comb(17,i)*(16**(8-i)-1) for i in range(z,8)) for z in range(8)]
    assert t<=18,t
    codes=[summap(values,b) for b in basis];N=1<<t
    zero=np.zeros(N,dtype=np.uint8)
    for ray in range(17):
        w=np.zeros(N,dtype=np.uint8)
        for j,k in enumerate(codes):
            i=1<<j;w[i:2*i]=w[:i]^((k>>(4*ray))&15)
        zero+=w==0
    cc=np.bincount(zero[1:],minlength=8);assert len(cc)==8
    return list(map(int,cc))
project=[];normal=np.zeros(65536,dtype=np.uint32)
for x in range(1,65536):
    j=((x&-x).bit_length()-1)//4
    if (x>>(4*j))&15==1:project.append(x)
project=np.array(project,dtype=np.uint32)
for k in range(1,16):normal[sc[k,project]]=project
def solve():
    classes=conjugacy()
    (D/'conjugacy.txt').write_text(''.join(f'{k} {n}\n' for k,n in classes))
    ans=[[0]*4 for _ in range(8)]
    for code,mult in classes:
        j,s=op(code);smap=np.zeros(65536,dtype=np.uint32)
        for k,val in enumerate(s):smap^=((arr>>k)&1)*val
        stable=project[normal[smap[project]]==project]
        for k in range(1,16):
            _,h=echelon([col^scale(1<<i,k) for i,col in enumerate(j)])
            if not h:continue
            nz=rootcounts(h)
            ds=smap^sc[k];present=np.zeros(65536,dtype=np.bool_);present[ds]=True
            kernel=int(np.sum(ds==0));inter=0
            for t in range(16):inter+=int(present[sc[t,stable]].sum())
            assert (kernel*inter)%16==0
            fixed=(1,kernel,len(stable),kernel*inter//16-len(stable))
            for z,num in enumerate(nz):
                for i,g in enumerate(fixed):ans[z][i]+=mult*num*g
    with (D/'counts.tsv').open('w') as o:
        print('z J_shapes same_line_S_including_zero complementary_rank1_S rank2_S',file=o)
        for z,v in enumerate(ans):
            assert all(t%(15*244800)==0 for t in v)
            print(z,*(t//(15*244800) for t in v),file=o)
    print('conjugacy classes',len(classes),'input group',sum(n for _,n in classes))
    print((D/'counts.tsv').read_text())
if __name__=='__main__':solve()
