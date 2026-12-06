"""Check each three-bit pencil by graph displacements and by derivative-image translates."""
from pathlib import Path
from functools import reduce
from operator import xor
from itertools import product
root=Path(__file__).resolve().parent
def linear(matrix, y):
    return reduce(xor, ((matrix >> (3*j)) & 7 for j in range(3) if y >> j & 1), 0)
def rank(vs):
    span={0}
    for v in vs:span |= {x^v for x in span}
    return len(span).bit_length()-1
print('pencil translate_span APN_offsets transpose_test graph_axis')
for line in (root/'pencil_fibres.txt').read_text().splitlines()[1:]:
    code, *_=map(int,line.split())
    rows=[reduce(xor,(code >> (9*i) & 511 for i in range(3) if x >> i & 1),0) for x in range(8)]
    kernel=[next(k for k in range(1,8) if linear(rows[k],a)==0) for a in range(1,8)]
    ts=[linear(rows[a],k) for a,k in enumerate(kernel,1)]
    bs=[[linear(rows[x],y) for y in range(8)] for x in range(8)]
    na=good=raw=0
    for tail in product(range(8),repeat=4):
        q=[0,0,0,tail[0],0,tail[1],tail[2],tail[3]]
        ims=[{q[y]^q[y^a] for y in range(8)} for a in range(1,8)]
        apn=all(len(i)==4 for i in ims); na+=apn
        exact=apn and all(i.isdisjoint({v^t for v in i}) for t,i in zip(ts,ims))
        good+=exact
        def graph_ok(a):
            ds={(a^bs[x][a],bs[y][x]^bs[y^a][x]^q[y]^q[y^a])
                for x in range(8) for y in range(8) if y<(y^a)}
            return len(ds)==32
        direct=all(graph_ok(a) for a in range(1,8))
        assert direct==exact
        raw+=direct
    print(code,rank(ts),na,good,raw,flush=True)
