import Init
namespace RoundFive
section
variable {V : Type} (add : V → V → V) (zero : V)
variable [Std.Associative add] [Std.Commutative add]
variable (zr : ∀ x, add x zero = x) (zz : ∀ x, add x x = zero)
local infixl:65 " ⊞ " => add
def four (u v w t : V) := ((u ⊞ v) ⊞ w) ⊞ t
def dd (Q : V → V) (x a c : V) := four add (Q x) (Q (x ⊞ a)) (Q (x ⊞ c)) (Q ((x ⊞ a) ⊞ c))
def row (A : V → V) (B : V → V → V) (Q : V → V) (x y : V) := (A y ⊞ B x y) ⊞ Q x
def plane (R : V → V → V) (x y a b c d : V) := four add (R x y) (R (x ⊞ a) (y ⊞ b))
  (R (x ⊞ c) (y ⊞ d)) (R ((x ⊞ a) ⊞ c) ((y ⊞ b) ⊞ d))
def independent (a b c d : V) := (a,b) ≠ (zero,zero) ∧ (c,d) ≠ (zero,zero) ∧ (a,b) ≠ (c,d)
def graphAPN (R : V → V → V) := ∀ a b c d : V, independent zero a b c d → ∀ x y,
  ¬(plane add R x y a b c d = zero ∧ plane add R y x b a d c = zero)
include zr zz
theorem cancelEq (x y : V) : x ⊞ y = zero ↔ x = y := by
  constructor
  · intro e
    calc
      x = x ⊞ (y ⊞ y) := by rw [zz, zr]
      _ = (x ⊞ y) ⊞ y := (Std.Associative.assoc _ _ _).symm
      _ = y ⊞ (x ⊞ y) := Std.Commutative.comm _ _
      _ = y := by rw [e, zr]
  · intro h; exact h ▸ zz y
theorem mixed (A Q : V → V) (B : V → V → V)
    (al : ∀ u v, A (u ⊞ v) = A u ⊞ A v)
    (bl : ∀ u v w, B (u ⊞ v) w = B u w ⊞ B v w)
    (br : ∀ u v w, B u (v ⊞ w) = B u v ⊞ B u w)
    (x y a b c d : V) :
    plane add (row add A B Q) x y a b c d = dd add Q x a c ⊞ (B a d ⊞ B c b) := by
  let ans := dd add Q x a c ⊞ (B a d ⊞ B c b)
  let twice := fun z => z ⊞ z
  calc
    _ = ans ⊞ (twice (A y) ⊞ twice (A y) ⊞ twice (A b) ⊞ twice (A d) ⊞
          twice (B x y) ⊞ twice (B x y) ⊞ twice (B x b) ⊞ twice (B x d) ⊞
          twice (B a y) ⊞ twice (B a b) ⊞ twice (B c y) ⊞ twice (B c d)) := by
       unfold ans twice plane row dd four
       simp only [al, bl, br]
       ac_rfl
    _ = _ := by dsimp only [twice,ans]; simp only [zz,zr]

theorem bilinearExact (A Q : V → V) (B : V → V → V)
    (al : ∀ u v, A (u ⊞ v) = A u ⊞ A v)
    (bl : ∀ u v w, B (u ⊞ v) w = B u w ⊞ B v w)
    (br : ∀ u v w, B u (v ⊞ w) = B u v ⊞ B u w) :
    graphAPN add zero (row add A B Q) ↔
      ∀ a b c d : V, independent zero a b c d →
        ¬ ((∃ x, dd add Q x a c = B a d ⊞ B c b) ∧
           (∃ y, dd add Q y b d = B b c ⊞ B d a)) := by
  constructor
  · intro h a b c d it e
    obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := e
    apply h a b c d it x y
    exact ⟨(mixed add zero zr zz A Q B al bl br _ _ _ _ _ _).trans ((cancelEq add zero zr zz _ _).2 hx),
           (mixed add zero zr zz A Q B al bl br _ _ _ _ _ _).trans ((cancelEq add zero zr zz _ _).2 hy)⟩
  · intro h a b c d it x y e
    apply h a b c d it
    exact ⟨⟨x,(cancelEq add zero zr zz _ _).1 ((mixed add zero zr zz A Q B al bl br _ _ _ _ _ _).symm.trans e.1)⟩,
           ⟨y,(cancelEq add zero zr zz _ _).1 ((mixed add zero zr zz A Q B al bl br _ _ _ _ _ _).symm.trans e.2)⟩⟩
end
#print axioms mixed
#print axioms bilinearExact
end RoundFive
