import BoundaryReflection
import Septic
open Lean Elab Term
namespace MarkedSix
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def hc : Nat → List Nat
 | 2016 => [185, 77, 235, 188, 188, 87, 16, 89]
 | 2018 => [62, 126, 173, 19, 18, 240, 147, 142]
 | 2020 => [170, 151, 224, 34, 207, 224, 154, 75]
 | 3040 => [136, 168, 29, 206, 35, 64, 21, 132]
 | 3936 => [55, 241, 119, 78, 79, 122, 172, 103]
 | 3937 => [86, 74, 2, 236, 236, 94, 171, 234]
 | 12768 => [124, 43, 39, 111, 223, 42, 38, 205]
 | 12770 => [124, 139, 211, 102, 54, 99, 219, 205]
 | _ => []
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
theorem shape2016 : (Septic.roots 0x591057bcbceb4db9 63 && marked 63 0 0x591057bcbceb4db9)=true := by decide +kernel
#print axioms shape2016
theorem shape2018 : (Septic.roots 0x8e93f01213ad7e3e 63 && marked 63 2 0x8e93f01213ad7e3e)=true := by decide +kernel
#print axioms shape2018
theorem shape2020 : (Septic.roots 0x4b9ae0cf22e097aa 63 && marked 63 4 0x4b9ae0cf22e097aa)=true := by decide +kernel
#print axioms shape2020
theorem shape3040 : (Septic.roots 0x84154023ce1da888 95 && marked 95 0 0x84154023ce1da888)=true := by decide +kernel
#print axioms shape3040
theorem shape3936 : (Septic.roots 0x67ac7a4f4e77f137 123 && marked 123 0 0x67ac7a4f4e77f137)=true := by decide +kernel
#print axioms shape3936
theorem shape3937 : (Septic.roots 0xeaab5eecec024a56 123 && marked 123 1 0xeaab5eecec024a56)=true := by decide +kernel
#print axioms shape3937
theorem shape12768 : (Septic.roots 0xcd262adf6f272b7c 399 && marked 399 0 0xcd262adf6f272b7c)=true := by decide +kernel
#print axioms shape12768
theorem shape12770 : (Septic.roots 0xcddb633666d38b7c 399 && marked 399 2 0xcddb633666d38b7c)=true := by decide +kernel
#print axioms shape12770
end MarkedSix
