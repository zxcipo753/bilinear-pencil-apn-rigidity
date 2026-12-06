import Init
namespace AffineAxis
section
variable {V : Type} (add : V→V→V) (zero : V)
variable [Std.Associative add] [Std.Commutative add]
variable (zr : ∀ x, add x zero=x) (dd : ∀ x,add x x=zero)
local infixl:65 " ⊞ " => add
def R (L : V→V→V) (Q : V→V) (x y : V) := L x y ⊞ Q x
/-- Equality of nontrivial graph displacements determines their unordered pair of labels. -/
def sidon (r : V→V→V) := ∀ x y z w i j k l : V, (x,y)≠(z,w) →
  x ⊞ z=i ⊞ k → y ⊞ w=j ⊞ l → r x y ⊞ r z w=r i j ⊞ r k l →
  r y x ⊞ r w z=r j i ⊞ r l k → (x,y)=(i,j) ∨ (x,y)=(k,l)
def diff (L : V→V→V) (Q : V→V) (a x y : V) := R add L Q y x ⊞ R add L Q (y ⊞ a) x
include zr dd
theorem cancelPair (x y z : V) : (x ⊞ y) ⊞ (x ⊞ z)=y ⊞ z := by
  calc
    _ = (x ⊞ x) ⊞ (y ⊞ z) := by ac_rfl
    _ = (y ⊞ z) ⊞ zero := by rw [dd]; exact Std.Commutative.comm _ _
    _ = _ := zr _
theorem tail (x y : V) : x ⊞ (x ⊞ y)=y := by
  calc
    _ = (x ⊞ x) ⊞ y := (Std.Associative.assoc _ _ _).symm
    _ = y ⊞ zero := by rw [dd];exact Std.Commutative.comm _ _
    _ = _ := zr _
theorem axis (L : V→V→V) (Q : V→V) (lin : ∀ x u v,L x (u ⊞ v)=L x u ⊞ L x v)
    (h : sidon add (R add L Q)) (a x y i j : V) (ha : a≠zero)
    (same : L x a=L i a) (eq : diff add L Q a x y=diff add L Q a i j) :
    x=i ∧ (y=j ∨ y=j ⊞ a) := by
  have nz : (x,y)≠(x,y ⊞ a) := by
    intro e
    have v:=congrArg (fun p : V×V=>y ⊞ p.2) e
    change y ⊞ y=y ⊞ (y ⊞ a) at v
    rw [dd,tail add zero zr dd] at v
    exact ha v.symm
  have first (u t : V) : R add L Q u t ⊞ R add L Q u (t ⊞ a)=L u a := by
    unfold R
    rw [lin]
    calc
      _ = (L u t ⊞ L u t) ⊞ ((Q u ⊞ Q u) ⊞ L u a) := by ac_rfl
      _ = L u a := by
        rw [dd,dd,show zero ⊞ L u a=L u a ⊞ zero from Std.Commutative.comm _ _,zr,
          show zero ⊞ L u a=L u a ⊞ zero from Std.Commutative.comm _ _,zr]
  have e:=h x y x (y ⊞ a) i j i (j ⊞ a) nz
    ((dd x).trans (dd i).symm)
    ((tail add zero zr dd y a).trans (tail add zero zr dd j a).symm)
    ((first x y).trans (same.trans (first i j).symm)) eq
  cases e with
  | inl v => exact ⟨congrArg Prod.fst v,.inl (congrArg Prod.snd v)⟩
  | inr v => exact ⟨congrArg Prod.fst v,.inr (congrArg Prod.snd v)⟩
end

theorem noDupImage {U V:Type} (xs : List U) (f : U→V) (h : xs.Nodup)
    (inj : ∀ u,u∈xs → ∀ v,v∈xs → f u=f v → u=v) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨nx,tail⟩:=List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro e
      obtain ⟨y,hy,hyx⟩:=List.mem_map.mp e
      exact nx ((inj y (.tail _ hy) x (.head _) hyx) ▸ hy)
    · exact ih tail (fun u hu v hv=>inj u (.tail _ hu) v (.tail _ hv))
/-- For a fixed first displacement, the domain consists of a set of rows times
    one representative from each of the unordered pairs in the axis direction. -/
theorem atMostTwo {U V : Type} (labels : List U) (out : List V) (f : U→V)
    (rows half : Nat) (positive : 0<half) (q : out.length=2*half)
    (cartesian : labels.length=rows*half) (nd : labels.Nodup)
    (all : ∀ x,f x∈out) (inj : ∀ x,x∈labels → ∀ y,y∈labels → f x=f y → x=y) : rows≤2 := by
  have nd':=(noDupImage _ f nd inj)
  have sub : labels.map f ⊆ out := by
    intro x hx
    obtain ⟨y,_,rfl⟩:=List.mem_map.mp hx
    exact all y
  have n:=nd'.length_le_of_subset sub
  rw [List.length_map,cartesian,q] at n
  exact Nat.le_of_mul_le_mul_right n positive
#print axioms axis
#print axioms atMostTwo
end AffineAxis
