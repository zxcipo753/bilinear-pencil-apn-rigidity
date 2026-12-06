import FiniteSearch
namespace PencilFour
def collisionFree (p q : Nat) := ∀ h x y : Nat,h<256 → x<256 → y<256 → h≠0 → x≠y → x^^^h≠y →
  high p q x ^^^ high p q (x^^^h) ≠ high p q y ^^^ high p q (y^^^h)

theorem hitContradicts {p q w : Nat} (h : hit p q w=true) : ¬collisionFree p q := by
  intro free
  let a:=w%256;let x:=(w>>>8)%256;let y:=(w>>>16)%256
  change (((a != 0 && x != y) && (x^^^a) != y) && (high p q x ^^^ high p q (x^^^a)==high p q y ^^^ high p q (y^^^a)))=true at h
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact (free a x y (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    h.1.1.1 h.1.1.2 h.1.2) h.2

theorem noOffsetCompletion {p k t c tab q : Nat} {exc : List (Nat×Nat)}
    (accepted : check p k t c tab exc=true) (legal : admissible tab stages 0 q) :
    ¬collisionFree p q := by
  simp only [check,Bool.and_eq_true] at accepted
  obtain ⟨w,bad⟩:=pathCollision accepted.2 legal
  exact hitContradicts bad
#print axioms hitContradicts
#print axioms noOffsetCompletion
end PencilFour
