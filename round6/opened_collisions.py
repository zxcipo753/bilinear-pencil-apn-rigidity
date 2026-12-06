"""Convert each labelled four-point certificate into four inputs of the actual open permutation."""
from collections import Counter
from pathlib import Path
import numpy as np
p=Path(__file__).resolve().parent/'pencil'
inputs=np.arange(256,dtype=np.uint16)
directions=np.arange(1,256,dtype=np.uint16)[:,None]
degree_counts=Counter()
out=p/'opened_witnesses.tsv'
with out.open('w') as ledger:
    ledger.write('representative\tnormalized_Q\tinput0\tinput1\tinput2\tinput3\toutput_difference\tdelta\n')
    for record in (p/'exceptions.txt').read_text().splitlines():
        ix,tensor,offset,witness=map(int,record.split())
        def branch(x,y):
            value=(offset>>(4*x)&15)^y
            for i in range(4):
                for j in range(4):
                    if (x>>i)&(y>>j)&1:
                        value^=tensor>>(16*i+4*j)&15
            return value
        left=np.empty(256,dtype=np.uint16)
        right=np.empty(256,dtype=np.uint16)
        for xy in range(256):
            x,y=divmod(xy,16)
            left[xy]=16*branch(x,y)+x
            right[xy]=16*branch(y,x)+y
        assert len(np.unique(left))==len(np.unique(right))==256
        sbox=np.zeros(256,dtype=np.uint16);sbox[left]=right
        h=witness&255;x=witness>>8&255;y=witness>>16&255
        a,b,c,d=map(int,left[[x,x^h,y,y^h]])
        assert len({a,b,c,d})==4 and a^b==c^d
        output=int(sbox[a]^sbox[b]);assert output==int(sbox[c]^sbox[d])
        values=sbox[inputs[None,:]^directions]^sbox[inputs][None,:]
        table=np.bincount(((directions<<8)|values).ravel(),minlength=65536)
        delta=int(table.max());assert table[((a^b)<<8)|output]>=4 and delta>=4
        degree_counts[delta]+=1
        ledger.write('\t'.join(map(str,(ix,offset,a,b,c,d,output,delta)))+'\n')
assert sum(degree_counts.values())==464
print('actual opened tables checked',sum(degree_counts.values()),'full differential uniformity distribution',dict(sorted(degree_counts.items())))
