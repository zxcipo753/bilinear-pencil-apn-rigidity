"""Check all source records, certificate receipts and contiguous per-shape intervals. Rebuild the inventory."""
from pathlib import Path
from collections import defaultdict
from hashlib import sha256
from struct import unpack_from
import json,re
root=Path(__file__).resolve().parent
shapes=[127,319,367,415,871]
def sources(path):
    lines=(root/path).read_text().splitlines()
    data={}
    for line in lines:
        s,a,b,n,w,*_=line.split()
        k=tuple(map(int,(s,a,b)));assert k not in data;data[k]=(int(n),int(w))
    return data
gen=sources('scan.log');audit=sources('check.log');assert gen==audit
native={}
for p in (root/'lean_native').glob('*.txt'):
    for line in p.read_text().splitlines():
        s,a,b,n,total=map(int,line.split());k=s,a,b
        assert k not in native and b-a==n
        native[k]=n
assert native=={k:n for k,(n,w) in gen.items()}
orbits={int(s):tuple(map(int,[m,n,d])) for s,m,n,d in (l.split() for l in (root/'burnside.log').read_text().splitlines())}
inventory=[];rows=[];sha=sha256()
def digest(path):return sha256(path.read_bytes()).hexdigest()
for s in shapes:
    reps=(root/f'orbits-{s}.bin').read_bytes()
    total=0;directions=0;certbytes=0
    for tag,(n,w) in sorted(gen.items()):
        sh,a,b=tag
        if sh!=s:continue
        assert total==a and n==b-a
        stem=f'{sh}-{a}-{b}';src=root/'certificates'/f'{stem}.bits';form=root/'lean_corpus'/f'S{sh}R{a}.lean'
        raw=src.read_bytes();pos=cnt=0
        checkrows=list(map(int,(root/'audit'/f'{stem}.txt').read_text().split()))
        assert checkrows==[sh,a,b,n,w]
        with form.open() as f:
            header=[next(f).rstrip() for _ in range(4)]
            assert header==['import BoundaryReflection','namespace BoundaryKernel.Corpus','set_option maxRecDepth 100000','set_option maxHeartbeats 0']
            for j in range(a,b):
                sz=unpack_from('<H',raw,pos)[0];pos+=2
                assert 0<sz<271 and raw[pos+sz-1]
                bits=int.from_bytes(raw[pos:pos+sz],'little');pos+=sz;cnt+=bits.bit_count()
                z=unpack_from('<I',reps,4*j)[0]
                assert next(f).rstrip()==f'theorem s{sh}r{j} : (boundary_certificate% {sh} {z} {hex(bits)}) = true := by decide +kernel'
            assert f.read()=='end BoundaryKernel.Corpus\n'
        assert cnt==w and pos==len(raw)
        ds=sha256(raw).hexdigest();df=digest(form)
        payload=f'{stem} {ds} {df} {n} {w}\n'
        sha.update(payload.encode());inventory.append(payload);directions+=w;total=b;certbytes+=len(raw)
    assert len(reps)==4*total==4*orbits[s][1]
    rows.append(dict(shape=s,effective=orbits[s][0],full=total,deficient=orbits[s][2],directions=directions,certificate_bytes=certbytes))
out=dict(shapes=rows,shards=len(gen),native_full=sum(r['full'] for r in rows),
    compact_lean_sources_verified=sum(r['full'] for r in rows),directions=sum(r['directions'] for r in rows),
    deficient=sum(r['deficient'] for r in rows),catalogue_digest_sha256=sha.hexdigest())
(root/'inventory.sha256.txt').write_text(''.join(inventory))
(root/'results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
