import PencilFour
namespace PencilFour
theorem visitedDigit (w : Nat) (test : Nat→Bool) {n j v : Nat}
    (lo : j≤v) (hi : v<j+n) (present : (w>>>v)%2=1)
    (good : branches w test n j=true) : test v=true := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    have nz : (w>>>j) ≠ 0 := by
      intro h
      have hv : v=j+(v-j) := by omega
      have eq : w>>>v=(w>>>j)>>>(v-j) := by rw [←Nat.shiftRight_add,hv];congr 2 <;> omega
      rw [eq,h,Nat.zero_shiftRight] at present
      contradiction
    rw [branches,if_neg (by simpa using nz),Bool.and_eq_true] at good
    by_cases hj : v=j
    · subst v
      simpa [present] using good.1
    · exact ih (j:=j+1) (by omega) (by omega) good.2

/-- An admissible path assigns a value to each free truth-table entry. The choices
are precisely digits retained by the local plane tests. -/
def admissible (tab : Nat) : List (Nat×List Nat) → Nat → Nat → Prop
 | [],q,result => q=result
 | (x,rs)::ss,q,result => ∃ v, v<16 ∧ ((opts q tab rs 65535)>>>v)%2=1 ∧
     admissible tab ss (q ||| (v<<<(4*x))) result

theorem pathCollision {p tab q result : Nat} {exc : List (Nat×Nat)} {ss : List (Nat×List Nat)}
    (good : walk p tab exc ss q=true) (legal : admissible tab ss q result) :
    ∃ w, hit p result w=true := by
  induction ss generalizing q with
  | nil =>
    change q=result at legal
    subst result
    obtain ⟨⟨v,w⟩,_,h⟩:=List.any_eq_true.mp good
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨e,k⟩:=h
    exact ⟨w,e ▸ k⟩
  | cons entry tail ih =>
    obtain ⟨x,rs⟩:=entry
    obtain ⟨v,hv,bit,next⟩:=legal
    apply ih _ next
    exact visitedDigit (opts q tab rs 65535) (fun d=>walk p tab exc tail (q ||| (d<<<(4*x)))) (n:=16) (j:=0) (v:=v) (Nat.zero_le v) (by omega) bit good
#print axioms visitedDigit
#print axioms pathCollision
end PencilFour
