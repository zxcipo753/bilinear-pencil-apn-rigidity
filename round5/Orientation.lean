import Init
namespace Orientation
section
variable {V : Type} (plus : V → V → V) (zero : V)
variable [Std.Associative plus] [Std.Commutative plus]
variable (right0 : ∀ x, plus x zero=x) (twice0 : ∀ x, plus x x=zero)
local infixl:65 " ⊞ " => plus
def step (U : V → V) (a b : V) := ∃ x z, x ≠ z ∧ x ⊞ z = a ∧ U x ⊞ U z = b
def oriented (U : V → V) := ∀ a b, step plus U a b → ¬step plus U b a
/-- The rectangle criterion uses the actual four row/column labels. -/
def rectangleForbidden (U : V → V) := ∀ x z y w, x≠z → y≠w →
        x ⊞ z = U y ⊞ U w → y ⊞ w ≠ U x ⊞ U z
theorem oriented_exact (U : V → V) : oriented plus U ↔ rectangleForbidden plus U := by
  constructor
  · intro h x z y w nx ny p q
    exact h _ _ ⟨x,z,nx,rfl,rfl⟩ ⟨y,w,ny,q,p.symm⟩
  · intro h a b s t
    obtain ⟨x,z,nx,e,f⟩:=s
    obtain ⟨y,w,ny,g,i⟩:=t
    exact h x z y w nx ny (e.trans i.symm) (g.trans f.symm)

include right0 twice0
private theorem interchange (a b c : V) : (a ⊞ b) ⊞ c = (a ⊞ c) ⊞ b := by
  calc
    _ = a ⊞ (b ⊞ c) := Std.Associative.assoc _ _ _
    _ = a ⊞ (c ⊞ b) := congrArg (plus a) (Std.Commutative.comm _ _)
    _ = _ := (Std.Associative.assoc _ _ _).symm
private theorem move (a b c d : V) (e : a ⊞ b = c ⊞ d) : a ⊞ c = b ⊞ d := by
  have cancel (u v : V) : (u ⊞ v) ⊞ v = u := by
    calc
      _ = u ⊞ (v ⊞ v) := Std.Associative.assoc _ _ _
      _ = u := by rw [twice0,right0]
  calc
    a ⊞ c = ((a ⊞ b) ⊞ b) ⊞ c := congrArg (fun u => u ⊞ c) (cancel a b).symm
    _ = ((c ⊞ d) ⊞ b) ⊞ c := congrArg (fun u => (u ⊞ b) ⊞ c) e
    _ = ((c ⊞ d) ⊞ c) ⊞ b := interchange plus zero right0 twice0 _ _ _
    _ = ((d ⊞ c) ⊞ c) ⊞ b := congrArg (fun u => (u ⊞ c) ⊞ b) (Std.Commutative.comm _ _)
    _ = d ⊞ b := congrArg (fun u => u ⊞ b) (cancel d c)
    _ = b ⊞ d := Std.Commutative.comm _ _
theorem completeMapping [DecidableEq V] (U : V → V) (h : oriented plus U) {x z : V}
   (same : x ⊞ U x = z ⊞ U z) : x=z := by
  have eq := move plus zero right0 twice0 _ _ _ _ same
  by_cases nx : x=z
  · exact nx
  exfalso
  have arc : step plus U (x ⊞ z) (x ⊞ z) := ⟨x,z,nx,rfl,eq.symm⟩
  exact h _ _ arc arc
end

def rowCount {V : Type} (e : V → V → Bool) (a : V) : List V → Nat
  | [] => 0
  | x::xs => (if e a x then 1 else 0) + rowCount e a xs
def arcs {V : Type} (e : V → V → Bool) (xs : List V) := (xs.map fun a => rowCount e a xs).sum
def cap : Nat → Nat | 0 => 0 | n+1 => n+cap n
theorem against {V : Type} (e : V → V → Bool) (h : ∀ a b, e a b=true → e b a=false)
   (a : V) (xs : List V) : rowCount e a xs + rowCount (fun x y => e y x) a xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    cases p : e a x <;> cases q : e x a
    all_goals first
      | exact False.elim (Bool.noConfusion ((h a x p).symm.trans q))
      | simp only [rowCount,p,q,Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega
theorem addColumn {V : Type} (e : V → V → Bool) (a : V) (xs ys : List V) :
    (ys.map (fun z => rowCount e z (a::xs))).sum =
    rowCount (fun x y => e y x) a ys + (ys.map (fun z => rowCount e z xs)).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change ((if e y a then 1 else 0) + rowCount e y xs) + (ys.map (fun z => rowCount e z (a::xs))).sum =
      ((if e y a then 1 else 0) + rowCount (fun x y => e y x) a ys) +
        (rowCount e y xs + (ys.map (fun z => rowCount e z xs)).sum)
    rw [ih]
    omega
theorem capacity {V : Type} (e : V → V → Bool) (h : ∀ a b, e a b=true → e b a=false)
   (xs : List V) : arcs e xs ≤ cap xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    have noLoop : e a a=false := by
      cases v : e a a with
      | false => rfl
      | true => exact v.symm.trans (h a a v)
    have t := against e h a xs
    change rowCount e a (a::xs) + (xs.map (fun z => rowCount e z (a::xs))).sum ≤ xs.length + cap xs.length
    rw [addColumn, rowCount, noLoop]
    simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
    change rowCount e a xs + (rowCount (fun x y => e y x) a xs + arcs e xs) ≤ _
    omega
theorem twiceCapacity (n : Nat) : 2*cap n + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 2*(n+cap n) + (n+1) = (n+1)*(n+1)
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
theorem excludesFullHalf (q h t : Nat) (even : q=2*h) (positive : 0<h)
    (fullRows : t=(q-1)*h) (orientation : t≤cap (q-1)) : False := by
  have v := twiceCapacity (q-1)
  have qp : q-1+1=q := by omega
  have prod : (q-1)*q = (q-1)*(q-1) + (q-1) := by
    calc
      _ = (q-1)*((q-1)+1) := congrArg (fun x => (q-1)*x) qp.symm
      _ = _ := Nat.mul_succ _ _
  have hh : (q-1)*q = 2*t := by
    calc
      _ = (q-1)*(2*h) := congrArg (fun x => (q-1)*x) even
      _ = 2*((q-1)*h) := by rw [←Nat.mul_assoc,Nat.mul_comm (q-1) 2,Nat.mul_assoc]
      _ = _ := congrArg (fun u => 2*u) fullRows.symm
  omega
#print axioms oriented_exact
#print axioms completeMapping
#print axioms capacity
#print axioms excludesFullHalf
end Orientation
