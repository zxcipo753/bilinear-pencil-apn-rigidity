import Init
namespace BooleanCube
abbrev Bits := List Bool
def wt : Bits → Nat
 | [] => 0
 | false :: v => wt v
 | true :: v => wt v + 1

/-- Quantification over exactly n input bits, without quotient or function extensionality. -/
def onCube : Nat → (Bits → Prop) → Prop
 | 0, p => p []
 | n+1, p => onCube n (fun v => p (false::v)) ∧ onCube n (fun v => p (true::v))
theorem liftTwo : (n : Nat) → (p q r : Bits → Prop) →
  (∀ v, p v → q v → r v) → onCube n p → onCube n q → onCube n r
 | 0, _, _, _, h, hp, hq => h [] hp hq
 | n+1, _, _, _, h, hp, hq =>
    ⟨liftTwo n _ _ _ (fun v => h (false::v)) hp.1 hq.1,
     liftTwo n _ _ _ (fun v => h (true::v)) hp.2 hq.2⟩

def degree : (n k : Nat) → (Bits → Bool) → Prop
 | 0, _, _ => True
 | n+1, 0, f => degree n 0 (fun v => f (false::v)) ∧
                  onCube n (fun v => f (true::v) = f (false::v))
 | n+1, k+1, f => degree n (k+1) (fun v => f (false::v)) ∧
         degree n k (fun v => Bool.xor (f (false::v)) (f (true::v)))

private theorem xorSelf (a : Bool) : Bool.xor a a = false := by cases a <;> rfl
private theorem xorLeft {a b : Bool} (h : Bool.xor a b = false) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem lowWeightDetermines : (n k : Nat) → (f : Bits → Bool) → degree n k f →
    (c : Bool) → onCube n (fun x => wt x ≤ k → f x = c) → onCube n (fun x => f x = c)
  | 0, _, _, _, _, test => test (Nat.zero_le _)
  | n+1, 0, f, h, c, test => by
      have lo := lowWeightDetermines n 0 _ h.1 c test.1
      exact ⟨lo, liftTwo n _ _ _ (fun _ l e => Eq.trans e l) lo h.2⟩
  | n+1, k+1, f, h, c, test => by
      have lo := lowWeightDetermines n (k+1) _ h.1 c test.1
      have dz := lowWeightDetermines n k _ h.2 false (liftTwo n _ _ _ (fun v e0 e1 hx =>
        (congrArg (fun a => Bool.xor a (f (true::v))) (e0 (Nat.le_trans hx (Nat.le_succ k)))).trans
        ((congrArg (Bool.xor c) (e1 (Nat.succ_le_succ hx))).trans (xorSelf c))) test.1 test.2)
      exact ⟨lo, liftTwo n _ _ _ (fun _ l d => (xorLeft d).symm.trans l) lo dz⟩

#print axioms lowWeightDetermines
end BooleanCube
