"""Independent sector classification from all input matrices and Grassmann coordinates."""
from itertools import combinations
import numpy as np
from audit_cubic import X,M,P,read,xor_audit

bar=P[16]
theta=next(x for x in range(256) if bar[x]!=x)
def det(a,b):return M[a,bar[b]]^M[bar[a],b]
a=np.repeat(X,256);b=np.tile(X,256)
delta=M[a,bar[a]]^M[b,bar[b]]
u=delta!=0;a,b,delta=a[u],b[u],delta[u]
assert len(a)==61200
def orbit(coeff):
    cols=[]
    for k,c,d,df in ((4,coeff[0],coeff[1],delta),(8,coeff[2],coeff[3],P[4][delta])):
        for z in (1,theta):
            x=M[df,M[P[k][a],z]^M[P[k][b],bar[z]]]
            cols.append(M[c,x]^M[d,bar[x]])
    vals=np.array([det(cols[i],cols[j]) for i,j in combinations(range(4),2)])
    nz=vals[np.argmax(vals!=0,axis=0),np.arange(len(a))]
    assert np.all(nz!=0)
    rows=M[vals,P[254][nz]].astype(np.int64)
    ids=np.sum(rows<<(8*np.arange(6)[:,None]),axis=0)
    return set(np.unique(ids).tolist())
def main():
    seen=set();pending=set();dict_lut={};rows=read('block_orbits.txt')[1:]
    proofs={int(l.split()[0]) for l in read('block_xor_certificates.txt')}
    for line in rows:
        root,size,sparse,*co=map(int,line.split())
        os=orbit(co)
        assert len(os)==size and seen.isdisjoint(os)
        seen.update(os)
        if root in proofs:
            lut=np.zeros(256,dtype=np.uint8)
            for e,c in zip((21,81,76,196),co):lut^=M[c,P[e]]
            dict_lut[root]=lut
        else:
            assert co==[1,0,0,0];pending.add(root)
    assert len(seen)==(256+1)*(256+16+1) and len(pending)==1
    print('all 61200 input maps per representative, rank two Grassmann points', len(seen),'orbits',len(rows))
    print('raw rank two, rank one, rank zero',len(seen)*61200,(16**4-1)//15*255,1)
    print('truth table XOR audit, representatives and planes',xor_audit(None,dict_lut))
    print('remaining rank-two representative x^21 checked by cubic_audit')
if __name__=='__main__':main()
