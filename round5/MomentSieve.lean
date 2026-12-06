import IndicatorSound

namespace MomentSieve

open BooleanCube IndicatorSound

private theorem sumFalse {M : Type} (ms : List M) (b : M → Bits → Bool) (z : Bits)
    (h : ∀ m, m ∈ ms → b m z = false) : sum b ms z = false := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    change Bool.xor (b m z) (sum b ms z) = false
    rw [h m (.head _), ih (fun j hj => h j (.tail _ hj))]
    rfl

def combined {W M : Type} (ws : List W) (ms : List M) (p : W → Bits → Bool)
    (moment multiplier : M → Bits → Bool) (z : Bits) : Bool :=
  Bool.xor (sum p ws z) (sum (fun j y => moment j y && multiplier j y) ms z)

/-- A quadratic unit identity with multiples of necessary permutation moments forces
a four-point collision at every permuting completion. -/
theorem permutationMomentSieve {W M : Type} (n : Nat) (ws : List W) (ms : List M)
    (p : W → Bits → Bool) (moment multiplier : M → Bits → Bool)
    (perm collision : Bits → Prop)
    (planeSound : ∀ w, w ∈ ws → ∀ z, p w z = true → collision z)
    (vanish : ∀ j, j ∈ ms → ∀ z, perm z → moment j z = false)
    (quadratic : degree n 2 (combined ws ms p moment multiplier))
    (low : onCube n (fun z => wt z ≤ 2 → combined ws ms p moment multiplier z = true)) :
    onCube n (fun z => perm z → collision z) := by
  apply mapCube n _ _ _ (lowWeightDetermines n 2 _ quadratic true low)
  intro z unit hp
  have zero := sumFalse ms (fun j y => moment j y && multiplier j y) z (by
    intro j hj
    rw [vanish j hj z hp]
    rfl)
  unfold combined at unit
  rw [zero, Bool.xor_false] at unit
  obtain ⟨w, hw, yes⟩ := witnessed p ws z unit
  exact planeSound w hw z yes

#print axioms permutationMomentSieve
end MomentSieve
