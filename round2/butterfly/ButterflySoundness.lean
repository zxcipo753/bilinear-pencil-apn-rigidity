import Init

/- Applied independently of the half width, to the additive group of a binary vector space. -/
namespace ButterflySoundness
section
variable {V : Type} (add : V → V → V) (zero : V)
variable [Std.Associative add] [Std.Commutative add]
variable (zero_right : ∀ x, add x zero = x) (cancel : ∀ x, add x x = zero)
local infixl:65 " ⊞ " => add
def four (a b c d : V) : V := ((a ⊞ b) ⊞ c) ⊞ d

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

theorem distribute (a b c d e f g h : V) :
    four add (a ⊞ e) (b ⊞ f) (c ⊞ g) (d ⊞ h) =
    four add a b c d ⊞ four add e f g h := by
  unfold four
  rw [cross add a e b f, cross add (a ⊞ b) (e ⊞ f) c g,
      cross add ((a ⊞ b) ⊞ c) ((e ⊞ f) ⊞ g) d h]

include zero_right cancel

omit [Std.Commutative add] in
theorem pairedZero (a b : V) : four add a a b b = zero := by
  calc
    four add a a b b = (a ⊞ a) ⊞ (b ⊞ b) := Std.Associative.assoc _ _ _
    _ = zero := by rw [cancel a, cancel b, zero_right]

theorem pairedRowSound (a b c d e f g h r s A B C D : V)
    (left : four add a b c d = zero)
    (right : four add e f g h = four add A B C D) :
    four add (a ⊞ r) (b ⊞ r) (c ⊞ s) (d ⊞ s) = zero ∧
    four add (e ⊞ A) (f ⊞ B) (g ⊞ C) (h ⊞ D) = zero := by
  constructor
  · rw [distribute, left, pairedZero add zero zero_right cancel, zero_right]
  · rw [distribute, right, cancel]

theorem exchange {a b c d : V} (h : a ⊞ b = c ⊞ d) : a ⊞ c = b ⊞ d := by
  calc
    a ⊞ c = (a ⊞ b) ⊞ (b ⊞ c) := by
      calc
        a ⊞ c = (a ⊞ c) ⊞ zero := (zero_right _).symm
        _ = (a ⊞ c) ⊞ (b ⊞ b) := by rw [cancel b]
        _ = (a ⊞ b) ⊞ (c ⊞ b) := cross add a c b b
        _ = _ := congrArg (add (a ⊞ b)) (Std.Commutative.comm c b)
    _ = (c ⊞ d) ⊞ (b ⊞ c) := by rw [h]
    _ = (d ⊞ c) ⊞ (b ⊞ c) := congrArg (fun t => t ⊞ (b ⊞ c)) (Std.Commutative.comm c d)
    _ = (d ⊞ b) ⊞ (c ⊞ c) := cross add d c b c
    _ = (b ⊞ d) ⊞ (c ⊞ c) := congrArg (fun t => t ⊞ (c ⊞ c)) (Std.Commutative.comm d b)
    _ = b ⊞ d := by rw [cancel, zero_right]

theorem rectangleParity (P U Q : V → V) (x z y w : V)
    (h : U x ⊞ U z = y ⊞ w) :
    four add (P (y ⊞ U x) ⊞ Q x) (P (w ⊞ U x) ⊞ Q x)
             (P (y ⊞ U z) ⊞ Q z) (P (w ⊞ U z) ⊞ Q z) = zero := by
  have e1 : y ⊞ U x = w ⊞ U z := exchange add zero zero_right cancel h.symm
  have sw : w ⊞ y = U x ⊞ U z := by
    calc
      w ⊞ y = y ⊞ w := Std.Commutative.comm _ _
      _ = _ := h.symm
  have e2 : w ⊞ U x = y ⊞ U z := exchange add zero zero_right cancel sw
  rw [distribute, e1, e2, pairedZero add zero zero_right cancel, zero_right]
  calc
    four add (P (w ⊞ U z)) (P (y ⊞ U z)) (P (y ⊞ U z)) (P (w ⊞ U z)) =
        (P (w ⊞ U z) ⊞ P (y ⊞ U z)) ⊞ (P (y ⊞ U z) ⊞ P (w ⊞ U z)) := Std.Associative.assoc _ _ _
    _ = (P (w ⊞ U z) ⊞ P (y ⊞ U z)) ⊞ (P (w ⊞ U z) ⊞ P (y ⊞ U z)) :=
      congrArg (add (P (w ⊞ U z) ⊞ P (y ⊞ U z))) (Std.Commutative.comm _ _)
    _ = zero := cancel _

theorem transposedSupportRect (P U Q : V → V) (x z y w : V)
    (s : U x ⊞ U z = y ⊞ w) (t : U y ⊞ U w = x ⊞ z) :
    four add (P (y ⊞ U x) ⊞ Q x) (P (w ⊞ U x) ⊞ Q x)
             (P (y ⊞ U z) ⊞ Q z) (P (w ⊞ U z) ⊞ Q z) = zero ∧
    four add (P (x ⊞ U y) ⊞ Q y) (P (z ⊞ U y) ⊞ Q y)
             (P (x ⊞ U w) ⊞ Q w) (P (z ⊞ U w) ⊞ Q w) = zero :=
  ⟨rectangleParity add zero zero_right cancel P U Q x z y w s,
   rectangleParity add zero zero_right cancel P U Q y w x z t⟩
end
#print axioms pairedRowSound
#print axioms transposedSupportRect
end ButterflySoundness
