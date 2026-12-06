"""Emit independently checkable parameter masks, coordinate transports, and the shared tensor catalogue."""
from pathlib import Path
from collections import defaultdict
import struct
root=Path(__file__).resolve().parent
p=root/'pencil';out=p/'label_lean';out.mkdir(exist_ok=True)
post=[v for v, in struct.iter_unpack('<Q',(p/'post_reps.bin').read_bytes())]
assert len(set(post))==len(post)==10321
groups=[sum(v<<(64*j) for j,v in enumerate(post[i:i+64])) for i in range(0,len(post),64)]
def tree(lo,hi):
    if hi-lo==1:return hex(groups[lo])
    mid=(lo+hi)//2
    return f'(if i<{mid} then {tree(lo,mid)} else {tree(mid,hi)})'
(root/'PostCatalogue.lean').write_text('import Init\nnamespace PostCatalogue\ndef packed (i : Nat) : Nat := '+tree(0,len(groups))+'\ndef atIndex (i : Nat) := (packed (i/64)>>>(64*(i%64)))%2^64\nend PostCatalogue\n')
rows=defaultdict(list)
for k,t,n,a,b in struct.iter_unpack('<QIIII',(p/'label_witness.bin').read_bytes()):
    assert n<len(post);rows[k].append((t,t+(n<<16)+(a<<30)+(b<<46)))
head='import LabelCover\nnamespace RoundSixTransports\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
allCounts=0
for i,(k,n) in enumerate([tuple(map(int,l.split())) for l in (p/'label_ledger.tsv').read_text().splitlines()]):
    items=sorted(rows[k]);assert len(items)==len(set(t for t,r in items))==n
    allCounts+=n
    mask=sum(1<<t for t,r in items); cert=head+f'theorem parameters{i} : LabelCover.validMask {k}={hex(mask)} := by decide +kernel\n#print axioms parameters{i}\nend RoundSixTransports\n'
    (out/f'Mask{i}.lean').write_text(cert)
    for j in range(0,65536,4096):
        group=[r for t,r in items if j<=t<j+4096]
        if not group:continue
        block=(mask>>j)%2**4096
        cert=head+f'def rows{i}b{j} : List Nat := ['+','.join(map(hex,group))+']\n'
        cert+=f'theorem transports{i}b{j} : LabelCover.segment {k} {j} {hex(block)} rows{i}b{j}=true := by decide +kernel\n#print axioms transports{i}b{j}\nend RoundSixTransports\n'
        (out/f'Transport{i}b{j}.lean').write_text(cert)
assert len(rows)==62 and allCounts==248432
