"""Actual six-ray J cores, with no S terms. Also count the marked rank-one shapes."""
from itertools import combinations
from actions import *
def group_images():
    mats=[(a,b,c,d) for a in K for b in K for c in K for d in K
          if M[a,d]!=M[b,c] and next(v for v in (a,b,c,d) if v)!=0 and next(v for v in (a,b,c,d) if v)==1]
    pts=K+[256]
    def images(mat,i):
        a,b,c,d=mat;dst=[]
        for x in pts:
            if x==256:u,v=a,c
            else:
                t=P[1<<i,x];u=M[a,t]^b;v=M[c,t]^d
            dst.append(K.index(int(M[u,P[254,v]])) if v else 16)
        return tuple(dst)
    gens=[images(z,i) for z,i in [((1,1,0,1),0),((0,1,1,0),0),((int(P[17,3]),0,0,1),0),((1,0,0,1),1)]]
    return gens, ((images(h,i)) for i in range(4) for h in mats)
def move(s,g):return sum(1<<g[i] for i in range(17) if s>>i&1)
def solve():
    gens,maps=group_images()
    left={sum(1<<j for j in v) for v in combinations(range(17),6)};original=len(left)
    out={};rootof={}
    while left:
        root=min(left);q=[root];left.remove(root)
        for s in q:
            rootof[s]=root
            for g in gens:
                z=move(s,g)
                if z in left:left.remove(z);q.append(z)
        out[root]=len(q)
    ties={r:[] for r in out};burn=0;markedburn=0
    for g in maps:
        for r in out:
            if move(r,g)==r:ties[r].append(g)
        seen=set();a=[1]+[0]*6
        for x in range(17):
            if x in seen:continue
            j=x;n=0
            while j not in seen:seen.add(j);n+=1;j=g[j]
            for i in range(6,n-1,-1):a[i]+=a[i-n]
        burn+=a[6]
        fixed=sum(g[i]==i for i in range(17))
        if fixed:
            # Remove one fixed point and count invariant five-sets in the complement.
            b=[a[0]]
            for i in range(1,6):b.append(a[i]-b[-1])
            markedburn+=fixed*b[5]
    assert burn==16320*len(out)
    countMarked=0
    with (ROOT/'six_cores.txt').open('w') as f:
        for r,n in out.items():
            marked={j for j in range(17) if r>>j&1};nmarks=0
            while marked:
                j=min(marked);orb={g[j] for g in ties[r]};marked-=orb;nmarks+=1
            countMarked+=nmarks
            # On projective coordinates (u,v), normalize the full-rank residual linear factor to u+theta*v.
            # Pull the functions back to E and recover the unique monomial coefficients by exact field sums.
            coord=invemb[X];u=np.array(K,dtype=np.uint8)[coord%16];v=np.array(K,dtype=np.uint8)[coord//16]
            h=X.copy()
            for j in range(17):
                if r>>j&1:h=M[h,v if j==16 else (u^M[K[j],v])]
            h=P[128,h] # inverse Frobenius over E
            coeff=[int(np.bitwise_xor.reduce(M[h,P[255-j]])) for j in J]
            assert np.all(np.bitwise_xor.reduce(M[np.array(coeff,dtype=np.uint8)[:,None],P[J]],axis=0)==h)
            print(r,n,nmarks,*coeff,file=f)
    assert markedburn==16320*countMarked
    print('six-sets',original,'rank-two semilinear shapes',len(out),'marked rank-one shapes',countMarked,'Burnside numerator',burn,markedburn)
if __name__=='__main__':solve()
