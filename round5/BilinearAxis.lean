import ButterflyExact
namespace BilinearAxis
open RoundFive

section
variable {V : Type} (add : V → V → V) (zero : V)
variable [Std.Associative add] [Std.Commutative add]
variable (zr : ∀ x, add x zero = x) (zz : ∀ x, add x x = zero)
local infixl:65 " ⊞ " => add
include zr zz

omit [Std.Associative add] [Std.Commutative add] in
private theorem zeroLeft (B : V → V → V)
    (bl : ∀ u v w, B (u ⊞ v) w = B u w ⊞ B v w) (v : V) : B zero v = zero := by
  calc
    B zero v = B (zero ⊞ zero) v := by rw [zr]
    _ = B zero v ⊞ B zero v := bl _ _ _
    _ = zero := zz _

omit [Std.Associative add] [Std.Commutative add] in
private theorem zeroRight (B : V → V → V)
    (br : ∀ u v w, B u (v ⊞ w) = B u v ⊞ B u w) (v : V) : B v zero = zero :=
  zeroLeft add zero zr zz (fun x y => B y x) (fun u t w => br w u t) v

omit [Std.Associative add] in
private theorem ddZero (Q : V → V) (x t : V) : dd add Q x zero t = zero := by
  unfold dd four
  rw [zr,zz,show zero ⊞ Q (x ⊞ t) = Q (x ⊞ t) ⊞ zero from Std.Commutative.comm _ _,zr,zz]

/-- In direction a the cross-row translate B(a,k) cannot belong to any second
derivative image of Q in directions (a,b), if the other slice kills (k,a). -/
theorem forbiddenTranslate (A Q : V → V) (B : V → V → V)
    (al : ∀ u v, A (u ⊞ v) = A u ⊞ A v)
    (bl : ∀ u v w, B (u ⊞ v) w = B u w ⊞ B v w)
    (br : ∀ u v w, B u (v ⊞ w) = B u v ⊞ B u w)
    (h : graphAPN add zero (row add A B Q)) {a k : V}
    (ha : a ≠ zero) (hk : k ≠ zero) (ker : B k a = zero) (b x : V) :
    dd add Q x a b ≠ B a k := by
  intro eq
  have ind : independent zero zero a k b :=
    ⟨fun e => ha (congrArg Prod.snd e),fun e => hk (congrArg Prod.fst e),
      fun e => hk (congrArg Prod.fst e).symm⟩
  apply (bilinearExact add zero zr zz A Q B al bl br).mp h zero a k b ind
  constructor
  · exact ⟨zero,by rw [ddZero add zero zr zz,zeroLeft add zero zr zz B bl,ker,zr]⟩
  · exact ⟨x,by rw [zeroRight add zero zr zz B br,zr]; exact eq⟩

/-- An APN butterfly with bilinear pencil forces its offset to be APN. -/
theorem offsetAPN (A Q : V → V) (B : V → V → V)
    (al : ∀ u v, A (u ⊞ v) = A u ⊞ A v)
    (bl : ∀ u v w, B (u ⊞ v) w = B u w ⊞ B v w)
    (br : ∀ u v w, B u (v ⊞ w) = B u v ⊞ B u w)
    (h : graphAPN add zero (row add A B Q)) {a b : V}
    (ha : a ≠ zero) (hb : b ≠ zero) (hab : a ≠ b) (x : V) :
    dd add Q x a b ≠ zero := by
  intro eq
  have ind : independent zero zero a zero b :=
    ⟨fun e => ha (congrArg Prod.snd e),fun e => hb (congrArg Prod.snd e),
      fun e => hab (congrArg Prod.snd e)⟩
  apply (bilinearExact add zero zr zz A Q B al bl br).mp h zero a zero b ind
  constructor
  · exact ⟨zero,by rw [ddZero add zero zr zz,zeroLeft add zero zr zz B bl,zeroLeft add zero zr zz B bl,zr]⟩
  · exact ⟨x,by rw [zeroRight add zero zr zz B br,zeroRight add zero zr zz B br,zr]; exact eq⟩

end
#print axioms forbiddenTranslate
#print axioms offsetAPN
end BilinearAxis
