import MarkedSix
open Lean
namespace SixIndependent
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def hc : Nat → List Nat
 | 63 => [73, 176, 244, 0, 221, 89, 185, 49]
 | 95 => [223, 237, 111, 0, 82, 80, 80, 14]
 | 123 => [91, 237, 231, 0, 251, 205, 124, 26]
 | 399 => [124, 0, 205, 0, 124, 162, 163, 205]
 | _ => []

def check (s z bitmap lut : Nat) (ws : List (Nat×Nat)) :=
 (hc s).length==8 && BoundaryKernel.bindRows ws 0 == some bitmap &&
 DirectionProof.verify lut (([11,26,41,56,131,146,161,176] : List Nat).zip (hc s) ++ (BoundaryKernel.termsOf 127 z).drop 8) (ws.map Prod.snd)
elab "six_certificate% " s:num ppSpace z:num ppSpace w:num : term => do
 let (lut,ws):=MarkedSix.expanded (hc s.getNat) z.getNat w.getNat
 return mkApp5 (mkConst `SixIndependent.check) (toExpr s.getNat) (toExpr z.getNat) (toExpr w.getNat) (toExpr lut) (toExpr ws)
#print axioms check
theorem root63 : (Septic.roots 0x31b959dd00f4b049 63 && Septic.six 63 0x31b959dd00f4b049) = true := by decide +kernel
#print axioms root63
theorem root95 : (Septic.roots 0xe505052006feddf 95 && Septic.six 95 0xe505052006feddf) = true := by decide +kernel
#print axioms root95
theorem root123 : (Septic.roots 0x1a7ccdfb00e7ed5b 123 && Septic.six 123 0x1a7ccdfb00e7ed5b) = true := by decide +kernel
#print axioms root123
theorem root399 : (Septic.roots 0xcda3a27c00cd007c 399 && Septic.six 399 0xcda3a27c00cd007c) = true := by decide +kernel
#print axioms root399
end SixIndependent
