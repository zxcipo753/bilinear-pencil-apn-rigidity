import Lean
import CompactData
import BoundaryKernel
open Lean Elab Term
namespace BoundaryReflection
/-- Untrusted witness expansion. Lean checks the resulting ground proposition in BoundaryKernel. -/
def descriptor (lut : ByteArray) (a b : Nat) : Nat := Id.run do
 let v (x : Nat) := CompactXor.byteAt lut x ^^^ CompactXor.byteAt lut (x^^^a) ^^^
                    CompactXor.byteAt lut (x^^^b) ^^^ CompactXor.byteAt lut (x^^^a^^^b)
 let c:=v 0
 let mut orth:=(1 <<< 256)-1
 for j in [:8] do orth:=orth &&& CompactXor.orth[(c^^^v (1<<<j))]!
 let n:=orth.log2
 let m:=(orth-(1<<<n)).log2
 let form (u : Nat) : Nat := Id.run do
   let mut f:=1-CompactXor.parity8 (u&&&c)
   let mut j:=1
   for e in [6,36,66,96,136] do
     let k:=CompactXor.powF e a ^^^ CompactXor.powF e b ^^^ CompactXor.powF e (a^^^b)
     for h in [:8] do
       f:=f + (CompactXor.parity8 (u&&&CompactXor.prod k (1<<<h)) <<< j)
       j:=j+1
   return f
 return a+(b<<<8)+(n<<<16)+(m<<<24)+(form n<<<32)+(form m<<<73)
def expand (sh z bitmap : Nat) : Nat × List (Nat×Nat) := Id.run do
 let h:=CompactXor.makeH (BoundaryKernel.hCoeffs sh)
 let lut:=CompactXor.makeLut h z
 let mut packed:=0
 for j in [:256] do packed:=packed*256+CompactXor.byteAt lut (255-j)
 let mut ws:=[]
 let mut bits:=bitmap
 for _ in [:bitmap.log2+1] do
   if bits==0 then break
   let i:=bits.log2
   let code:=BoundaryKernel.codeAt i
   ws:=(i,descriptor lut (code/256) (code%256))::ws
   bits:=bits-(1<<<i)
 return (packed,ws)
elab "boundary_certificate% " sh:num ppSpace z:num ppSpace bitmap:num : term => do
 let s:=sh.getNat
 let u:=z.getNat
 let w:=bitmap.getNat
 if ![127,319,367,415,871].contains s || u≥2^32 || w==0 || w.log2≥2159 then
   throwError "invalid seven-ray certificate header"
 let (lut,ws):=expand s u w
 return mkApp5 (mkConst `BoundaryKernel.certificate) (toExpr s) (toExpr u) (toExpr w) (toExpr lut) (toExpr ws)
end BoundaryReflection
