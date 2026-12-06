"""Use annihilating covectors to count the diagonal span, without binary row reduction."""
import numpy as np
import sys
p=np.fromfile(sys.argv[1],dtype='<u8');hist=np.zeros(5,dtype=np.int64)
for start in range(0,len(p),16384):
    chunk=p[start:start+16384]
    power=np.zeros(len(chunk),dtype=np.uint16)+65535
    for a in range(1,16):
        v=np.zeros(len(chunk),dtype=np.uint8)
        for i in range(4):
            for j in range(4):
                if (a>>i)&(a>>j)&1:v^=((chunk>>(16*i+4*j))&15).astype(np.uint8)
        annihilators=np.array([sum(1<<k for k in range(16) if (y&k).bit_count()%2==0) for y in range(16)],dtype=np.uint16)
        power&=annihilators[v]
    for s in np.unique(power):
        r=4-(int(s).bit_count().bit_length()-1);hist[r]+=np.count_nonzero(power==s)
print('\n'.join(f'{i} {int(n)}' for i,n in enumerate(hist)))
