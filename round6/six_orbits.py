"""Six-root, independent-J stabilizers, acting on rank-one S = output line times a trace."""
from pathlib import Path
import sys
sys.dont_write_bytecode=True
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'round5'))
from actions import M,P,K,Kidx,emb,invemb,J,rays,X,theta,np
out=root/'six'
km=np.array([[Kidx[int(M[a,b])] for b in K] for a in K],dtype=np.uint16)
def scales():
    vals=np.arange(65536,dtype=np.uint32)
    return np.array([sum(km[a,(vals>>(4*j))&15].astype(np.uint32)<<(4*j) for j in range(4)) for a in range(16)],dtype=np.uint32)
sc=scales()
line_coords=[1+(i<<4) for i in range(16)]+[16]
line=[int(emb[l]) for l in line_coords]
cod={}
for i,v in enumerate(line):
    for c in range(1,16):cod[int(M[v,K[c]])]=(i,c)
assert len(cod)==255
def normalize(shape,C):
    H=np.bitwise_xor.reduce(M[np.array(C,dtype=np.uint8)[:,None],P[J]],axis=0)
    a=next(x for x in range(1,256) if H[x])
    b=next(x for x in range(a+1,256) if H[x] and H[x] not in M[H[a],K])
    coords=np.arange(256)
    c=np.array(K,dtype=np.uint8)[coords%16];d=np.array(K,dtype=np.uint8)[coords//16]
    target=M[c,H[a]]^M[d,H[b]]
    h=np.repeat(X,256);j=np.tile(X,256)
    det=M[h,P[16,h]]^M[j,P[16,j]]
    h,j,det=h[det!=0],j[det!=0],det[det!=0]
    acts={}
    for f in range(4):
        ip=1 if f==0 else 1<<(8-f)
        keep=np.ones(len(h),dtype=bool)
        for k,r in enumerate(rays):
            t=P[1<<f,r]
            w=M[h,t]^M[j,P[16,t]]
            keep &= (H[w]==0)==bool(shape>>k&1)
        for v,w,D in zip(h[keep],j[keep],det[keep]):
            src=M[v,P[1<<f]]^M[w,P[16,P[1<<f]]]
            hg=P[ip,H[src]]
            perm=M[c,hg[a]]^M[d,hg[b]]
            assert len(np.unique(perm))==256
            op=np.empty(256,dtype=np.uint8);op[perm]=target
            assert np.array_equal(op[hg],H)
            lines=[cod[int(op[P[ip,e]])] for e in line]
            cols=[]
            for bit in range(16):
                u=emb[1<<(bit%8)]
                e=4 if bit<8 else 8
                m=D if bit<8 else P[4,D]
                co=M[M[m,u],P[e,v]] ^ P[16,M[M[m,u],P[e,w]]]
                val=int(invemb[P[ip,co]])
                cols.append(val<<(0 if bit<8 else 8))
            # Fold an otherwise ambiguous common K* scale into the first line.
            scale=lines[0][1]; inv=Kidx[int(P[254,K[scale]])]
            cols=tuple(int(sc[scale,z]) for z in cols)
            lines=tuple((l,int(km[k,inv])) for l,k in lines)
            key=(cols,lines)
            acts[key]=acts.get(key,0)+1
    return acts
def run():
    shapes=[]
    for row in (root.parent/'round5/six_cores.txt').read_text().splitlines():
        mask,n,_,*cs=map(int,row.split()); shapes.append((mask,n,cs))
    with (out/'actions.txt').open('w') as f,(out/'stabilizers.txt').open('w') as g,(out/'orbits.tsv').open('w') as report:
        print(*km.flatten(),file=f)
        print('shape stabilizers effective states orbit_count size_histogram',file=report)
        base=np.arange(65536,dtype=np.uint32); one=np.arange(1,65536,dtype=np.uint32)
        for s,n,cs in shapes:
            acts=normalize(s,cs)
            assert sum(acts.values())*n==244800
            print(s,0,*cs,file=f);print(s,len(acts),file=g)
            # Keep zero entries out of the rank-one sector. Numerically order flags by (line,trace).
            size=17*65535
            minimum=np.arange(size,dtype=np.uint32).reshape(17,-1)
            for (cols,lines),multiplicity in sorted(acts.items()):
                print(multiplicity,*cols,*(16*l+k for l,k in lines),file=g)
                trace=np.zeros(65536,dtype=np.uint32)
                for i,v in enumerate(cols):trace^=((base>>i)&1)*v
                assert len(np.unique(trace))==65536
                for l,(ll,fac) in enumerate(lines):
                    minimum[l]=np.minimum(minimum[l],ll*65535+sc[fac,trace[1:]]-1)
            minimum=minimum.ravel()
            hist=np.bincount(minimum,minlength=size);ids=np.flatnonzero(hist)
            assert np.array_equal(minimum[ids],ids) and int(hist.sum())==size
            counts,freq=np.unique(hist[ids],return_counts=True)
            flags=np.array([int(sc[line_coords[i//65535]%16,i%65535+1]) | int(sc[line_coords[i//65535]//16,i%65535+1])<<16 for i in map(int,ids)],dtype='<u4')
            flags.tofile(out/f'orbits-{s}.bin')
            rawhist=dict(zip(counts.tolist(),freq.tolist()))
            print(s,sum(acts.values()),len(acts),size,len(ids),rawhist,file=report,flush=True)
            print(s,'effective',len(acts),'orbits',len(ids),'mass',size,rawhist,flush=True)
if __name__=='__main__': run()
