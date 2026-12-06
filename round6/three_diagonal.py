from pathlib import Path
from itertools import product
root=Path(__file__).resolve().parent
def mat(m,x):return ((m&7) if x&1 else 0)^((m>>3&7) if x&2 else 0)^((m>>6&7) if x&4 else 0)
count=[0]*4
received=[]
for ln in (root.parent/'round5/pencil_fibres.txt').read_text().splitlines()[1:]:
    p=int(ln.split()[0]);b=[[0]*8 for _ in range(8)]
    for x in range(8):
        for y in range(8):b[x][y]=mat((p&511) if x&1 else 0,y)^mat((p>>9&511) if x&2 else 0,y)^mat((p>>18) if x&4 else 0,y)
    ks=[0]+[next(k for k in range(1,8) if b[k][a]==0) for a in range(1,8)]
    for code in range(4096):
        q=[0]*8
        for j,x in enumerate((3,5,6,7)):q[x]=code>>(3*j)&7
        images=lambda f:[{f[x]^f[x^a] for x in range(8)} for a in range(1,8)]
        def passes(S,cs):return all(len(i)==4 and not any((y^c) in i for y in i) for i,c in zip(S,cs))
        if not passes(images(q),[b[a][ks[a]] for a in range(1,8)]):continue
        count[0]+=1
        t=[b[a][a] for a in range(8)];g=[v^w for v,w in zip(q,t)]
        ims=images(g);apn=all(len(i)==4 for i in ims);count[1]+=apn
        diag=passes(ims,t[1:]);count[2]+=diag
        witness=next(((a,x,y) for a in range(1,8) for x in range(8) for y in range(8)
           if (g[x]^g[x^a]^g[y]^g[y^a])==t[a]),None)
        count[3]+=witness is not None
        received.append((p,code,apn,diag,witness))
print('axis survivors, diagonal G APN, full diagonal, cross-pair witnesses',*count)
for row in received:print(*row)
