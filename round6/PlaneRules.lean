import Diagonal
import BilinearAxis
namespace RoundSix
open RoundFive
section
variable {V : Type} (add : V → V → V) (o : V)
variable [Std.Associative add] [Std.Commutative add]
variable (zr : ∀ x, add x o=x) (zz : ∀ x, add x x=o)
local infixl:65 " ⊞ " => add
theorem ddSwap (Q : V→V) (x a b : V) : dd add Q x a b=dd add Q x b a := by
  have h : (x⊞a)⊞b=(x⊞b)⊞a := by ac_rfl
  unfold dd four
  rw [h]
  ac_rfl
include zr zz
theorem planeRules (A Q : V→V) (B : V→V→V) (k : V→V)
    (al : ∀ u v,A (u⊞v)=A u⊞A v) (bl : ∀ u v w,B (u⊞v) w=B u w⊞B v w)
    (br : ∀ u v w,B u (v⊞w)=B u v⊞B u w)
    (hk : ∀ v,v≠o → k v≠o ∧ B (k v) v=o)
    (apn : graphAPN add o (row add A B Q)) (a b x : V) (ha : a≠o) (hb : b≠o) (hab : a≠b) :
    dd add Q x a b≠o ∧ dd add (fun t=>B t t⊞Q t) x a b≠o ∧
    ∀ t, t=a ∨ t=b ∨ t=a⊞b →
      dd add Q x a b≠B t (k t) ∧ dd add (fun v=>B v v⊞Q v) x a b≠B t t := by
  have single (s r : V) (h : s≠o) :=
    And.intro (BilinearAxis.forbiddenTranslate add o zr zz A Q B al bl br apn h (hk s h).1 (hk s h).2 r x)
        (diagObstructions add o zr zz A Q B al bl br apn s r x h).1
  refine ⟨BilinearAxis.offsetAPN add o zr zz A Q B al bl br apn ha hb hab x,
    (diagObstructions add o zr zz A Q B al bl br apn a b x ha).2 hb hab, ?_⟩
  intro t h
  rcases h with e|e|e <;> rw [e]
  · exact single _ _ ha
  · rw [ddSwap add Q x a b,ddSwap add (fun v=>B v v⊞Q v) x a b]
    exact single _ _ hb
  · have nz := fun z => hab ((cancelEq add o zr zz a b).mp z)
    have rebase (F : V→V) : dd add F x (a⊞b) a=dd add F x a b :=
      (ddSwap add F x _ _).trans (ddRebase add o zr zz F x a b)
    rw [←rebase Q,←rebase (fun v=>B v v⊞Q v)]
    exact single _ _ nz

theorem commonLeftKernel (A Q : V→V) (B : V→V→V)
    (al : ∀ u v,A (u⊞v)=A u⊞A v) (bl : ∀ u v w,B (u⊞v) w=B u w⊞B v w)
    (br : ∀ u v w,B u (v⊞w)=B u v⊞B u w)
    (k : V) (nz : k≠o) (ker : ∀ v,B k v=o) : ¬graphAPN add o (row add A B Q) := by
  intro apn
  have h:=BilinearAxis.forbiddenTranslate add o zr zz A Q B al bl br apn nz nz (ker k) o o
  apply h
  unfold dd four
  rw [zr,zr,ker]
  calc
    _ = (Q o⊞Q o)⊞(Q (o⊞k)⊞Q (o⊞k)) := by ac_rfl
    _ = o := by rw [zz,zz,zr]
end
#print axioms planeRules
#print axioms commonLeftKernel
end RoundSix
