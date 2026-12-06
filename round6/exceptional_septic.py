"""Build the 821-coordinate evaluation system for the exceptional five-ray cubic."""
from itertools import combinations
from pathlib import Path
import sys
sys.dont_write_bytecode=True
import numpy as np
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'round5'))
from kernel_replay import J,M,P,emb,probes,planes,image

DATA=HERE/'rankone/z4-5'
UNIT=(1<<821)-1
PROBE_POINTS=[0]+[1<<j for j in range(40)]+[(1<<i)|(1<<j) for i,j in combinations(range(40),2)]
COORDINATES=[UNIT]+[sum(((n>>j)&1)<<k for k,n in enumerate(PROBE_POINTS)) for j in range(40)]

def pack(values):
    return int.from_bytes(np.packbits(values,bitorder='little').tobytes(),'little')

class IndicatorSystem:
    """Echelon rows retain the subset of original constraints yielding each row."""
    def __init__(self):
        self.pivots={}
        self.labels=[]

    def add(self,row,label):
        source=1<<len(self.labels)
        self.labels.append(label)
        while row:
            pivot=row.bit_length()-1
            if pivot not in self.pivots:
                self.pivots[pivot]=row,source
                break
            other,proof=self.pivots[pivot]
            row^=other
            source^=proof
        target=UNIT
        proof=0
        while target:
            pivot=target.bit_length()-1
            if pivot not in self.pivots:
                return None
            other,subset=self.pivots[pivot]
            target^=other
            proof^=subset
        return [label for j,label in enumerate(self.labels) if proof>>j&1]

    def checkpoint(self):
        return dict(self.pivots),len(self.labels)

    def restore(self,state):
        pivots,n=state
        self.pivots=dict(pivots)
        del self.labels[n:]

def polynomial():
    entry=(DATA/'audit/23839-0-47.txt').read_text().splitlines()[1].split()
    assert entry[0]=='pending'
    i,z=map(int,entry[1:])
    inputs=(DATA/'orbits-23839.bin').read_bytes()
    assert int.from_bytes(inputs[4*i:4*(i+1)],'little')==z==0x910000
    coeff=next(list(map(int,line.split()[2:])) for line in (DATA/'actions.txt').read_text().splitlines() if line.startswith('23839 '))
    r=int(emb[0x91])
    terms=list(zip(J,coeff))+[(21,int(M[2,r])),(81,int(M[2,P[16][r]]))]
    return terms,np.bitwise_xor.reduce(np.array([M[c,P[e]] for e,c in terms]),axis=0)

def unsplit_system():
    terms,lut=polynomial()
    bits=np.unpackbits((lut^probes)[:,:,None],bitorder='little',axis=2)
    span=IndicatorSystem()
    independent={}
    for i,(a,b,c) in enumerate(combinations(range(8),3)):
        val=pack((bits[:,:,a]*bits[:,:,b]*bits[:,:,c]).sum(axis=1)%2)
        residual=val
        while residual:
            j=residual.bit_length()-1
            if j not in independent:
                independent[j]=residual
                break
            residual^=independent[j]
        if residual:
            for j,coord in enumerate(COORDINATES):
                assert span.add(val&coord,('M',i,j)) is None
    print('independent moment forms',len(independent),'rank of their multiples',len(span.pivots))
    for w in planes:
        a,b=divmod(w,256)
        vals=image(lut,a,b)
        if len(vals)==64:
            low=probes[:,0]^probes[:,a]^probes[:,b]^probes[:,a^b]
            assert span.add(pack(np.isin(low,vals)),('W',w)) is None
    print('unsplit rank',len(span.pivots),'no unit identity','polynomial coefficients',terms)
    assert len(independent)==8 and len(span.pivots)==570
    return span

if __name__=='__main__':
    unsplit_system()
