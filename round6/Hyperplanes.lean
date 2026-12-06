import Init
namespace RoundSixNormals
section
variable {V D : Type} (add : V→V→V) (zero : V) (A : V→V) (B : V→V→V)
variable (linA : ∀ a b,A (add a b)=add (A a) (A b))
variable (linB : ∀ x a b,B x (add a b)=add (B x a) (B x b))
variable (eval : D→V→Bool) (linear : ∀ l a b,eval l (add a b)=Bool.xor (eval l a) (eval l b))
variable (normal : V→D)
variable (hyper : ∀ a,a≠zero → ∀ y,eval (normal a) y=false ↔ ∃ x,B x a=y)
variable (invert : ∀ a,a≠zero → ∀ x,B x a≠A a)
variable (only : ∀ l a,a≠zero → (∀ x,eval l (B x a)=false) → l=normal a)
include hyper invert
theorem avoids (a : V) (ha : a≠zero) : eval (normal a) (A a)=true := by
  cases eq : eval (normal a) (A a) with
  | true => rfl
  | false =>
    obtain ⟨x,h⟩:=(hyper a ha (A a)).mp eq
    exact False.elim (invert _ ha x h)
include linA linB linear only
theorem normalInjection (cancel : ∀ a b,add a b=zero → a=b)
    (a b : V) (ha : a≠zero) (hb : b≠zero) (h : normal a=normal b) : a=b := by
  apply Classical.byContradiction
  intro different
  have nz : add a b≠zero := fun e=>different (cancel _ _ e)
  have one:=avoids zero A B eval normal hyper invert a ha
  have two:=avoids zero A B eval normal hyper invert b hb
  have same : normal a=normal (add a b) := only _ _ nz (fun x=>by
    rw [linB,linear,(hyper a ha _).mpr ⟨x,rfl⟩,h,(hyper b hb _).mpr ⟨x,rfl⟩];rfl)
  have bad:=avoids zero A B eval normal hyper invert (add a b) nz
  rw [←same,linA,linear,one,h,two] at bad
  exact Bool.noConfusion bad
end
/-- Given a complete list of nonzero vectors and dual vectors, an injection of equal finite
cardinalities hits every covector. -/
theorem surjectiveList {V D : Type} (vs : List V) (ds : List D) (f : V→D)
    (n : (vs.map f).Nodup) (sz : vs.length=ds.length) (all : ∀ x,x∈ds) (y : D) :
    ∃ x,x∈vs ∧ f x=y := by
  apply List.mem_map.mp
  apply Classical.byContradiction
  intro miss
  have h:=(List.nodup_cons.mpr (And.intro miss n)).length_le_of_subset (l₂:=ds) (fun {z} _=>all z)
  rw [List.length_cons,List.length_map,sz] at h
  omega
#print axioms normalInjection
#print axioms surjectiveList
end RoundSixNormals
