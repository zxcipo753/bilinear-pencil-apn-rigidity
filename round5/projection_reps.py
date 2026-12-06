"""Absolute input/output orbits of the nonzero four-bit cubic quotient."""
from actions import *
def main():
    mats=[]
    def lin(a,b):
        j=int(M[b^M[a,theta],P[254,theta^P[16,theta]]])
        return a^j,j
    eps=int(P[17,3])
    for h,j,i in [(*lin(theta,1),0),(*lin(1,1^theta),0),(*lin(eps,theta),0),(1,0,1)]:
        D=M[h,P[16,h]]^M[j,P[16,j]]
        bits=[]
        for n in range(16):
            e=4 if n<8 else 8;det=D if n<8 else P[4,D]
            c=emb[1<<(n%8)]
            val=M[M[c,det],P[e,h]]^P[16,M[M[c,det],P[e,j]]]
            val=invemb[P[128 if i else 1,val]]
            bits.append(int(val)<<(0 if n<8 else 8))
        T=np.zeros(65536,dtype=np.uint16)
        for n,b in enumerate(bits):T^=b*((np.arange(65536,dtype=np.uint32)>>n)&1).astype(np.uint16)
        mats.append(T)
    code=np.arange(65536,dtype=np.uint32)
    pp=emb[code%256];qq=emb[code//256]
    key=np.empty(65536,dtype=np.uint32);key[0]=0
    for a in range(65536):
        if not a:continue
        b=next((a>>(4*i))&15 for i in range(4) if (a>>(4*i))&15)
        scale=P[254,K[b]]
        key[a]=int(invemb[M[scale,pp[a]]])+256*int(invemb[M[scale,qq[a]]])
    rem=set(key[1:].tolist());assert len(rem)==4369
    orbits={}
    while rem:
        r=min(rem);todo=[r];members={r};rem.remove(r)
        while todo:
            a=todo.pop()
            for t in mats:
                b=int(key[t[a]])
                if b in rem:rem.remove(b);todo.append(b);members.add(b)
        orbits[r]=len(members)
    for r,n in orbits.items():print(r,n,int(pp[r]),int(qq[r]))
if __name__=='__main__':main()
