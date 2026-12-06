import ButterflyExact
import AffineAxis
namespace RoundSix
open RoundFive
section
variable {V : Type} (add : V → V → V) (o : V)
variable [Std.Associative add] [Std.Commutative add]
variable (zr : ∀ x, add x o=x) (zz : ∀ x, add x x=o)
local infixl:65 " ⊞ " => add
include zr zz
private theorem trail (x a : V) : (x⊞a)⊞a=x := by
  calc
    _ = x ⊞ (a⊞a) := Std.Associative.assoc _ _ _
    _ = x := by rw [zz,zr]
theorem ddRebase (Q : V→V) (x a b : V) : dd add Q x a (a⊞b)=dd add Q x a b := by
  have h : (x⊞a)⊞(a⊞b)=x⊞b := by
    calc
      _ = ((x⊞a)⊞a)⊞b := (Std.Associative.assoc _ _ _).symm
      _ = _ := by rw [trail add o zr zz]
  unfold dd four
  rw [h,show x⊞(a⊞b)=(x⊞a)⊞b from (Std.Associative.assoc _ _ _).symm]
  ac_rfl
theorem diagDD (B : V→V→V) (Q : V→V) (bl : ∀ u v w,B (u⊞v) w=B u w⊞B v w)
    (br : ∀ u v w,B u (v⊞w)=B u v⊞B u w) (x a b : V) :
    dd add (fun y=>B y y⊞Q y) x a b = dd add Q x a b ⊞ (B a b ⊞ B b a) := by
  let A := fun _ : V=>o
  have z : ∀ u v,A (u⊞v)=A u⊞A v := fun _ _=>(zz o).symm
  have point (t : V) : row add A B Q t t=B t t⊞Q t := by
    unfold row A
    rw [show o⊞B t t=B t t⊞o from Std.Commutative.comm _ _,zr]
  have e:=mixed add o zr zz A Q B z bl br x x a a b b
  unfold plane at e
  simp only [point] at e
  exact e

theorem diagObstructions (A Q : V→V) (B : V→V→V)
    (al : ∀ u v,A (u⊞v)=A u⊞A v)
    (bl : ∀ u v w,B (u⊞v) w=B u w⊞B v w)
    (br : ∀ u v w,B u (v⊞w)=B u v⊞B u w)
    (apn : graphAPN add o (row add A B Q)) (a b x : V) (ha : a≠o) :
    (dd add (fun y=>B y y⊞Q y) x a b ≠ B a a) ∧
    (b≠o → a≠b → dd add (fun y=>B y y⊞Q y) x a b ≠ o) := by
  let p:=B a b⊞B b a
  have exactTest:=(bilinearExact add o zr zz A Q B al bl br).mp apn
  rw [diagDD add o zr zz B Q bl br]
  constructor
  · intro e
    have aa : (a,a)≠(o,o) := fun q=>ha (congrArg Prod.fst q)
    have nz : (b,a⊞b)≠(o,o) := by
      intro q
      have h:=congrArg Prod.snd q
      change a⊞b=o at h
      have k:=congrArg Prod.fst q
      change b=o at k
      rw [k,zr] at h;exact ha h
    have dif : (a,a)≠(b,a⊞b) := by
      intro q
      have t:=congrArg Prod.fst q
      change a=b at t
      have v:=congrArg Prod.snd q
      change a=a⊞b at v
      rw [←t,zz] at v;exact ha v
    have v:=congrArg (fun y=>y⊞p) e
    change (dd add Q x a b⊞p)⊞p = B a a⊞p at v
    rw [trail add o zr zz] at v
    apply exactTest a a b (a⊞b) ⟨aa,nz,dif⟩
    constructor
    · exact ⟨x,by rw [br,v];unfold p;ac_rfl⟩
    · exact ⟨x,by rw [ddRebase add o zr zz,bl,v];unfold p;ac_rfl⟩
  · intro hb hab e
    have t:=(cancelEq add o zr zz _ _).mp e
    apply exactTest a a b b ⟨fun q=>ha (congrArg Prod.fst q),fun q=>hb (congrArg Prod.fst q),fun q=>hab (congrArg Prod.fst q)⟩
    exact ⟨⟨x,t⟩,⟨x,t⟩⟩
end
#print axioms diagObstructions
end RoundSix
