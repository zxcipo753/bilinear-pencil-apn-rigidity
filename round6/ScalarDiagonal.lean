import AlternatingRadical
import DiagonalPartition
namespace RoundSixScalar
open RoundSixAlternating LinearShift

theorem alternatingSymmetric {V : Type} (add : V→V→V) (b : V→V→Bool)
    (l : ∀ u v w,b (add u v) w=Bool.xor (b u w) (b v w))
    (r : ∀ u v w,b u (add v w)=Bool.xor (b u v) (b u w))
    (alt : ∀ x,b x x=false) : ∀ x y,b x y=b y x := by
  intro x y
  have h:=alt (add x y)
  rw [l,r,r,alt,alt] at h
  cases hx : b x y <;> cases hy : b y x <;> simp_all

/-- An even-dimensional scalar slice with a radical of dimension one detects
some B(x,x). All vectors are listed with the two radical vectors first. -/
theorem evenDiagonalDetected {V D : Type} (add : V→V→V) (o : V)
    [Std.Associative add] [Std.Commutative add] (zr : ∀ x,add x o=x) (zz : ∀ x,add x x=o)
    (B : V→V→V) (l : ∀ u v w,B (add u v) w=add (B u w) (B v w))
    (r : ∀ u v w,B u (add v w)=add (B u v) (B u w))
    (eval : D→V→Bool) (el : ∀ d x y,eval d (add x y)=Bool.xor (eval d x) (eval d y))
    (normal : V→D) (a : V) (d : D) (matchNormal : normal a=d)
    (zeroRad : ∀ x,eval d (B x o)=false) (oneRad : ∀ x,eval (normal a) (B x a)=false)
    (sole : ∀ y,y≠o → (∀ x,eval d (B x y)=false) → d=normal y)
    (inj : ∀ y,y≠o → normal y=normal a → y=a)
    (tail : List V) (other : ∀ y,y∈tail → y≠o ∧ y≠a)
    (inv : translationSums add (o::a::tail)) (rank : V→Nat) (dist : ∀ x y,rank x=rank y → x=y)
    (m : Nat) (size : (o::a::tail).length=2^m) (even : m%2=0) :
    ∃ x,eval d (B x x)=true := by
  apply Classical.byContradiction
  intro h
  let b:=fun x y=>eval d (B x y)
  have left : ∀ u v w,b (add u v) w=Bool.xor (b u w) (b v w) := fun u v w=>by simp only [b,l,el]
  have right : ∀ u v w,b u (add v w)=Bool.xor (b u v) (b u w) := fun u v w=>by simp only [b,r,el]
  have alt (x : V) : b x x=false := by
    cases e : b x x with
    | false => rfl
    | true => exact False.elim (h ⟨x,e⟩)
  have rest (y : V) (hy : y∈tail) : ∃ x,b x y=true := by
    apply Classical.byContradiction
    intro no
    have allFalse (x : V) : b x y=false := by
      cases eq : b x y with
      | false => rfl
      | true => exact False.elim (no ⟨x,eq⟩)
    have eq:=sole y (other y hy).1 allFalse
    exact (other y hy).2 (inj y (other y hy).1 (eq.symm.trans matchNormal.symm))
  have parity:=twiceRadicalForcesOdd add o zr zz a tail (o::a::tail) rfl inv rank dist b left
     (alternatingSymmetric add b left right alt) alt zeroRad (fun x=>by change eval d (B x a)=false; rw [←matchNormal]; exact oneRad x) rest m size
  omega
#print axioms alternatingSymmetric
#print axioms evenDiagonalDetected
end RoundSixScalar
