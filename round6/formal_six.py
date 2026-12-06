"""Bind each finite XOR identity to its actual six-ray polynomial and build a replay corpus."""
from pathlib import Path
import hashlib,json,struct
root=Path(__file__).resolve().parent;old=root.parent/'round5';data=root/'six';ground=data/'lean';ground.mkdir(exist_ok=True)
rows=[list(map(int,l.split())) for l in (old/'six_cores.txt').read_text().splitlines()]
code='import MarkedSix\nopen Lean\nnamespace SixIndependent\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\ndef hc : Nat → List Nat\n'
code+=''.join(f' | {s} => {cs}\n' for s,n,k,*cs in rows)+' | _ => []\n'
code+='''
def check (s z bitmap lut : Nat) (ws : List (Nat×Nat)) :=
 (hc s).length==8 && BoundaryKernel.bindRows ws 0 == some bitmap &&
 DirectionProof.verify lut (([11,26,41,56,131,146,161,176] : List Nat).zip (hc s) ++ (BoundaryKernel.termsOf 127 z).drop 8) (ws.map Prod.snd)
elab "six_certificate% " s:num ppSpace z:num ppSpace w:num : term => do
 let (lut,ws):=MarkedSix.expanded (hc s.getNat) z.getNat w.getNat
 return mkApp5 (mkConst `SixIndependent.check) (toExpr s.getNat) (toExpr z.getNat) (toExpr w.getNat) (toExpr lut) (toExpr ws)
#print axioms check
'''
for s,n,k,*cs in rows:
    packed=hex(int.from_bytes(bytes(cs),'little'))
    code+=f'theorem root{s} : (Septic.roots {packed} {s} && Septic.six {s} {packed}) = true := by decide +kernel\n#print axioms root{s}\n'
(root/'SixIndependent.lean').write_text(code+'end SixIndependent\n')
src=(old/'CompactRunner.lean').read_text()
shapes='['+','.join(f'({s},CompactXor.makeH {cs})' for s,n,k,*cs in rows)+']'
src=src.replace('[(127,h127),(319,h319),(367,h367),(415,h415),(871,h871)]',shapes)
(root/'SixRunner.lean').write_text(src)
manifest=[];sample=[];aggregate={}
for s,n,k,*cs in rows:
    reps=[a[0] for a in struct.iter_unpack('<I',(data/f'orbits-{s}.bin').read_bytes())]
    wins=entries=0
    for start in range(0,len(reps),8192):
        end=min(start+8192,len(reps));name=f'{s}-{start}-{end}'
        raw=(data/'certificates'/f'{name}.bits').read_bytes();pos=0
        lines=['import SixIndependent','namespace SixIndependent.Corpus','set_option maxRecDepth 100000','set_option maxHeartbeats 0']
        planes=0;pending=[]
        for i in range(start,end):
            sz=int.from_bytes(raw[pos:pos+2],'little');pos+=2
            bitmap=int.from_bytes(raw[pos:pos+sz],'little');pos+=sz
            if not bitmap:pending.append(i);continue
            planes+=bitmap.bit_count();th=f's{s}r{i}'
            stmt=f'theorem {th} : (six_certificate% {s} {reps[i]} {hex(bitmap)})=true := by decide +kernel'
            lines.append(stmt)
            if i==start:sample.extend([stmt,f'#print axioms {th}'])
        assert pos==len(raw) and not pending
        audit=(data/'audit'/f'{name}.txt').read_text().splitlines()
        assert list(map(int,audit[0].split()))==[s,start,end,end-start,planes] and len(audit)==1
        lines+=['end SixIndependent.Corpus'];dest=ground/f'R{s}_{start}.lean';dest.write_text('\n'.join(lines)+'\n')
        wins+=end-start;entries+=planes
        manifest.append([name,end-start,planes,hashlib.sha256(raw).hexdigest(),hashlib.sha256(dest.read_bytes()).hexdigest()])
    aggregate[str(s)]={'orbits':wins,'planes':entries}
(ground/'manifest.json').write_text(json.dumps(manifest,indent=1)+'\n')
for j in range(0,len(sample),8):
    (ground/f'Sample{j//8}.lean').write_text('import SixIndependent\nnamespace SixIndependent.Sample\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+'\n'.join(sample[j:j+8])+'\nend SixIndependent.Sample\n')
(data/'counts.json').write_text(json.dumps(aggregate,indent=2)+'\n')
print(sum(t['orbits'] for t in aggregate.values()),sum(t['planes'] for t in aggregate.values()),len(manifest),'shards')
