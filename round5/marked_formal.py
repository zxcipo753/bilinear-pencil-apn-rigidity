from pathlib import Path
import hashlib,struct,sys
import numpy as np
from actions import ROOT
src=ROOT/'marked_six'
rows=[list(map(int,l.split())) for l in (src/'shapes.txt').read_text().splitlines()]
head='''import BoundaryReflection
import Septic
open Lean Elab Term
namespace MarkedSix
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def hc : Nat → List Nat
'''
for lab,s,j,o,*c in rows:head+=f' | {lab} => {c}\n'
head+=''' | _ => []
def terms (s z : Nat) := ([11,26,41,56,131,146,161,176] : List Nat).zip (hc s) ++ (BoundaryKernel.termsOf 127 z).drop 8
def check (s z bitmap lut : Nat) (ws : List (Nat×Nat)) :=
 (hc s).length==8 && BoundaryKernel.bindRows ws 0 == some bitmap && DirectionProof.verify lut (terms s z) (ws.map Prod.snd)
def marked (s j c : Nat) := CubicKernel.xs.all fun uv =>
 let u:=CubicKernel.pick Septic.kTable (uv%16)
 let v:=CubicKernel.pick Septic.kTable (uv/16)
 let x:=CubicKernel.xorB u (CubicKernel.mult 2 v)
 let line:=fun t=> if t==16 then v else CubicKernel.xorB u (CubicKernel.mult (CubicKernel.pick Septic.kTable t) v)
 let z:=Septic.cubic c x
 CubicKernel.mult z z==(List.range 17).foldl (fun val t=>if CubicKernel.bit s t==0 then val else CubicKernel.mult val (line t)) (line j)
def expanded (h : List Nat) (z bitmap : Nat) : Nat × List (Nat×Nat) := Id.run do
 let lut:=CompactXor.makeLut (CompactXor.makeH h) z
 let mut packed:=0
 for j in [:256] do packed:=packed*256+CompactXor.byteAt lut (255-j)
 let mut w:=bitmap
 let mut rows:=[]
 for _ in [:bitmap.log2+1] do
   if w==0 then break
   let i:=w.log2
   let p:=BoundaryKernel.codeAt i
   rows:=(i,BoundaryReflection.descriptor lut (p/256) (p%256))::rows
   w:=w-(1<<<i)
 return (packed,rows)
elab "marked_certificate% " a:num ppSpace u:num ppSpace w:num : term => do
 let (lut,rows):=expanded (hc a.getNat) u.getNat w.getNat
 return mkApp5 (mkConst `MarkedSix.check) (toExpr a.getNat) (toExpr u.getNat) (toExpr w.getNat) (toExpr lut) (toExpr rows)
#print axioms check
'''
for lab,s,j,o,*c in rows:
 v=hex(int.from_bytes(bytes(c),'little'))
 head+=f'theorem shape{lab} : (Septic.roots {v} {s} && marked {s} {j} {v})=true := by decide +kernel\n#print axioms shape{lab}\n'
head+='end MarkedSix\n'
(ROOT/'MarkedSix.lean').write_text(head)
ledger=[];cases=[];samples=[];miss=[]
for lab,s,j,o,*c in rows:
    reps=np.fromfile(src/f'orbits-{lab}.bin',dtype='<u4')
    raw=(src/'certificates'/f'{lab}-0-{len(reps)}.bits').read_bytes();pos=0;subtotal=0
    out=src/f'Cases{lab}.lean';body=['import MarkedSix\nnamespace MarkedSix.Corpus\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n']
    for i,z in enumerate(reps):
        n=int.from_bytes(raw[pos:pos+2],'little');w=int.from_bytes(raw[pos+2:pos+2+n],'little');pos+=2+n
        if not w:miss.append((lab,i,int(z)));continue
        t=f'theorem s{lab}r{i} : (marked_certificate% {lab} {int(z)} {hex(w)})=true := by decide +kernel\n'
        if i in (0,2113):samples.append(t+'#print axioms '+f's{lab}r{i}\n')
        body.append(t);subtotal+=w.bit_count()
    assert pos==len(raw)
    body.append('end MarkedSix.Corpus\n')
    out.write_text(''.join(body))
    ledger.append([lab,len(body)-2,subtotal,hashlib.sha256(out.read_bytes()).hexdigest()])
assert miss==[(12770,10,9502720)]
(src/'formal_inventory.txt').write_text('\n'.join(' '.join(map(str,z)) for z in ledger)+'\n')
(ROOT/'MarkedSample.lean').write_text('import MarkedSix\nnamespace ActualMarked\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+''.join(samples)+'end ActualMarked\n')
r='''import CompactData
open CompactXor
def word (x : ByteArray) (i n : Nat) : Nat := Id.run do
 let mut z:=0
 for k in [:n] do z:=z*256+byteAt x (i+n-k-1)
 return z
def main : IO Unit := do
 let root:=System.FilePath.mk "marked_six"
 for (id,coeffs) in (['''
r+=','.join(f'({s[0]},{s[4:]})' for s in rows)+'''] : List (Nat×List Nat)) do
   let h:=makeH coeffs
   let codes←IO.FS.readBinFile (root / s!"orbits-{id}.bin")
   let raw←IO.FS.readBinFile (root / "certificates" / s!"{id}-0-4369.bits")
   let mut offset:=0
   let mut checked:=0
   for j in [:4369] do
     let n:=word raw offset 2
     let z:=word codes (4*j) 4
     if n==0 then
       if id != 12770 || j != 10 || z != 9502720 then throw (IO.userError "unexpected exception")
     else
       if offset+2+n>raw.size || !verify h z (word raw (offset+2) n) then throw (IO.userError "false XOR")
       checked:=checked+1
     offset:=offset+2+n
   if offset != raw.size then throw (IO.userError "extra data")
   IO.println s!"{id} {checked}"
'''
(ROOT/'MarkedRunner.lean').write_text(r)
