import Orientation
import Butterfly
import ButterflySoundness
namespace ShiftOrientation
variable {V : Type} (add : V→V→V) (zero : V)
variable [Std.Associative add] [Std.Commutative add]
local infixl:65 " ⊞ " => add
theorem necessary (zr : ∀ x,add x zero=x) (zz : ∀ x,add x x=zero) (P U Q : V→V)
    (sid : ButterflyFour.sidonRows add (ButterflyFour.row add P U Q)) :
    Orientation.oriented add U := by
  apply (Orientation.oriented_exact add U).mpr
  intro x z y w nx ny a b
  let R:=ButterflyFour.row add P U Q
  have pair (i j t u : V) (h : t ⊞ u=U i ⊞ U j) :
      R i t ⊞ R j u=Q i ⊞ Q j := by
    have v:=ButterflySoundness.exchange add zero zr zz h
    unfold R ButterflyFour.row
    rw [ButterflyFour.cross add (P (t ⊞ U i)) (Q i) (P (u ⊞ U j)) (Q j), v, zz]
    exact (Std.Commutative.comm _ _).trans (zr _)
  have hy : R x y ⊞ R z w=R x w ⊞ R z y :=
    (pair x z y w b).trans (pair x z w y ((Std.Commutative.comm w y).trans b)).symm
  have hz : R y x ⊞ R w z=R w x ⊞ R y z :=
    (pair y w x z a).trans ((Std.Commutative.comm _ _).trans
      (pair w y x z (a.trans (Std.Commutative.comm _ _))).symm)
  cases sid x z y w w y nx (Std.Commutative.comm _ _) hy hz with
  | inl h=>exact ny (congrArg Prod.snd h)
  | inr h=>exact nx (congrArg Prod.fst h)
theorem shiftInjective [DecidableEq V] (P U Q : V→V)
    (sid : ButterflyFour.sidonRows add (ButterflyFour.row add P U Q)) (x z : V)
    (eu : U x=U z) : x=z := by
  by_cases nx :x=z
  · exact nx
  · let R:=ButterflyFour.row add P U Q
    have common : R x x ⊞ R z z=R x z ⊞ R z x := by
      unfold R ButterflyFour.row
      rw [eu]
      exact ButterflyFour.affineSwap add _ _ _ _
    cases sid x z x z z x nx (Std.Commutative.comm _ _) common (common.trans (Std.Commutative.comm _ _)) with
    | inl h=>exact congrArg Prod.snd h
    | inr h=>exact congrArg Prod.fst h
#print axioms necessary
#print axioms shiftInjective
end ShiftOrientation
