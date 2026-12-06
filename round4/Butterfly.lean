import Init
namespace ButterflyFour
section
variable {V : Type} (add : V → V → V) (zero : V)
variable [Std.Associative add] [Std.Commutative add]
variable (rightZero : ∀ x, add x zero = x) (doubleZero : ∀ x, add x x = zero)
local infixl:65 " ⊞ " => add
theorem swapTail (a b c : V) : (a ⊞ b) ⊞ c = (a ⊞ c) ⊞ b := by
  calc
    (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c) := Std.Associative.assoc _ _ _
    _ = a ⊞ (c ⊞ b) := congrArg (add a) (Std.Commutative.comm b c)
    _ = _ := (Std.Associative.assoc _ _ _).symm

theorem cross (a b c d : V) : (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
  calc
    (a ⊞ b) ⊞ (c ⊞ d) = ((a ⊞ b) ⊞ c) ⊞ d := (Std.Associative.assoc _ _ _).symm
    _ = ((a ⊞ c) ⊞ b) ⊞ d := congrArg (fun x => x ⊞ d) (swapTail add a b c)
    _ = _ := Std.Associative.assoc _ _ _

include rightZero doubleZero
omit [Std.Commutative add] in
theorem removeTwice (a b : V) : (a ⊞ b) ⊞ b = a := by
  calc
    _ = a ⊞ (b ⊞ b) := Std.Associative.assoc _ _ _
    _ = a := by rw [doubleZero, rightZero]
theorem common (a b c : V) : (a ⊞ b) ⊞ (a ⊞ c) = b ⊞ c := by
  calc
    _ = (a ⊞ a) ⊞ (b ⊞ c) := cross add a b a c
    _ = (b ⊞ c) ⊞ zero := by rw [doubleZero]; exact Std.Commutative.comm _ _
    _ = _ := rightZero _

def row (P U Q : V → V) (x y : V) := P (y ⊞ U x) ⊞ Q x

/-- A consequence of graph Sidonicity, expressed for pairs with different first labels.
    The two alternatives are the two ways that the unordered pairs can agree. -/
def sidonRows (R : V → V → V) := ∀ x z y w y' w' : V, x ≠ z →
  y ⊞ w = y' ⊞ w' →
  R x y ⊞ R z w = R x y' ⊞ R z w' →
  R y x ⊞ R w z = R y' x ⊞ R w' z →
  ((x,y) = (x,y') ∨ (x,y) = (z,w'))

theorem alignedDifferenceInjective (P U Q : V → V)
    (sid : sidonRows add (row add P U Q)) (x z : V) (hx : x ≠ z)
    (v v' : V)
    (eq : row add P U Q (v ⊞ U x) x ⊞ row add P U Q (v ⊞ U z) z =
          row add P U Q (v' ⊞ U x) x ⊞ row add P U Q (v' ⊞ U z) z) : v = v' := by
  have low : (v ⊞ U x) ⊞ (v ⊞ U z) = (v' ⊞ U x) ⊞ (v' ⊞ U z) := by
    rw [common add zero rightZero doubleZero, common add zero rightZero doubleZero]
  have high : row add P U Q x (v ⊞ U x) ⊞ row add P U Q z (v ⊞ U z) =
              row add P U Q x (v' ⊞ U x) ⊞ row add P U Q z (v' ⊞ U z) := by
    unfold row
    rw [removeTwice add zero rightZero doubleZero, removeTwice add zero rightZero doubleZero,
      removeTwice add zero rightZero doubleZero, removeTwice add zero rightZero doubleZero,
      common add zero rightZero doubleZero, common add zero rightZero doubleZero]
  cases sid x z _ _ _ _ hx low high eq with
  | inl h =>
    have e := congrArg (fun p : V × V => p.2 ⊞ U x) h
    exact (removeTwice add zero rightZero doubleZero v (U x)).symm.trans
      (e.trans (removeTwice add zero rightZero doubleZero v' (U x)))
  | inr h => exact False.elim (hx (congrArg Prod.fst h))
def bilinearRow (A : V → V) (B : V → V → V) (Q : V → V) (x y : V) :=
  (A y ⊞ B x y) ⊞ Q x

omit rightZero doubleZero in
theorem affineSwap (u v p q : V) :
    (u ⊞ p) ⊞ (v ⊞ q) = (v ⊞ p) ⊞ (u ⊞ q) := by
  calc
    _ = (u ⊞ v) ⊞ (p ⊞ q) := cross add u p v q
    _ = (v ⊞ u) ⊞ (p ⊞ q) := congrArg (fun z => z ⊞ (p ⊞ q)) (Std.Commutative.comm u v)
    _ = _ := (cross add v p u q).symm

omit doubleZero in
theorem commonKernelCollision (A Q : V → V) (B : V → V → V)
    (a b : V) (ha : zero ≠ a) (hb : zero ≠ b)
    (z0 : ∀ x, B zero x = zero) (z1 : ∀ x, B x zero = zero)
    (ba : B b a = zero) (ab : B a b = zero) :
    ¬ sidonRows add (bilinearRow add A B Q) := by
  intro sid
  have mirror : ∀ u v, B u v = zero →
      bilinearRow add A B Q zero zero ⊞ bilinearRow add A B Q u v =
      bilinearRow add A B Q zero v ⊞ bilinearRow add A B Q u zero := by
    intro u v h
    unfold bilinearRow
    rw [z0 zero, z0 v, z1 u, h, rightZero, rightZero]
    exact affineSwap add (A zero) (A v) (Q zero) (Q u)
  have other : bilinearRow add A B Q zero zero ⊞ bilinearRow add A B Q a b =
      bilinearRow add A B Q a zero ⊞ bilinearRow add A B Q zero b :=
    (mirror a b ab).trans (Std.Commutative.comm _ _)
  cases sid zero b zero a a zero hb (Std.Commutative.comm _ _) (mirror b a ba) other with
  | inl h => exact ha (congrArg Prod.snd h)
  | inr h => exact hb (congrArg Prod.fst h)
end
#print axioms alignedDifferenceInjective
#print axioms commonKernelCollision
end ButterflyFour
