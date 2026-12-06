import Interpolation
namespace IndicatorSound
open BooleanCube
variable {W : Type}
def sum (p : W→Bits→Bool) : List W→Bits→Bool
 | [],_ => false
 | w::ws,z => Bool.xor (p w z) (sum p ws z)
theorem witnessed (p : W→Bits→Bool) (ws : List W) (z : Bits) :
    sum p ws z=true → ∃ w, w∈ws ∧ p w z=true := by
  induction ws with
  | nil => intro h; exact Bool.noConfusion h
  | cons w ws ih =>
    intro h
    cases v : p w z with
    | true => exact ⟨w,.head _,v⟩
    | false =>
      change Bool.xor (p w z) (sum p ws z)=true at h
      rw [v] at h
      have t : sum p ws z=true := by cases e : sum p ws z <;> simp only [e] at h <;> first | rfl | contradiction
      obtain ⟨q,hq,hv⟩:=ih t
      exact ⟨q,.tail _ hq,hv⟩
theorem mapCube : (n : Nat) → (p q : Bits→Prop) → (∀ z,p z→q z) → onCube n p → onCube n q
 | 0,_,_,h,r => h [] r
 | n+1,_p,_q,h,⟨r,s⟩=>⟨mapCube n _ _ (fun z=>h (false::z)) r,mapCube n _ _ (fun z=>h (true::z)) s⟩
/-- The evidence per plane is a sound collision test. Weight at most two suffices
    for a quadratic sum, independently of the list of selected plane directions. -/
theorem allQuadraticCompletions (n : Nat) (ws : List W) (p : W→Bits→Bool) (collision : Bits→Prop)
   (membership : ∀ w, w∈ws → ∀ z,p w z=true → collision z)
   (quadratic : degree n 2 (sum p ws))
   (low : onCube n (fun z=>wt z≤2 → sum p ws z=true)) :
   onCube n collision := by
  apply mapCube n _ _ _ (lowWeightDetermines n 2 (sum p ws) quadratic true low)
  intro z e
  obtain ⟨w,hw,v⟩:=witnessed p ws z e
  exact membership w hw z v
#print axioms allQuadraticCompletions
end IndicatorSound
