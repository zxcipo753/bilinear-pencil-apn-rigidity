import MarkedSix
open Lean
namespace ScalarCorpus
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def hc (h : Nat) := (List.range 8).map (CubicKernel.pick h)
def check (h z bitmap lut : Nat) (ws : List (Nat×Nat)) :=
 BoundaryKernel.bindRows ws 0 == some bitmap &&
 DirectionProof.verify lut ((Septic.exps.zip (hc h)) ++ (BoundaryKernel.termsOf 127 z).drop 8) (ws.map Prod.snd)
elab "scalar_certificate% " h:num ppSpace z:num ppSpace w:num : term => do
 let (lut,ws):=MarkedSix.expanded (hc h.getNat) z.getNat w.getNat
 return mkApp5 (mkConst `ScalarCorpus.check) (toExpr h.getNat) (toExpr z.getNat) (toExpr w.getNat) (toExpr lut) (toExpr ws)
def isScalar (h : Nat) := CubicKernel.xs.all (fun x=>let y:=Septic.cubic h x; CubicKernel.powF y 16==y)
end ScalarCorpus
