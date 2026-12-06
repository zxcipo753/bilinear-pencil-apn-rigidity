import AffineAxis
namespace Colours
def flip {W : Type} (p : Bool×W) := (!p.1,p.2)
theorem sameSlot {W : Type} (s t : Bool×W) (h : s.2=t.2) : s=t ∨ s=flip t := by
  cases s with
  | mk a x =>
    cases t with
    | mk b y =>
      change x=y at h
      subst y
      cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl
/-- Choose coordinates in which the prescribed nonzero colour is (true,zero).
    The unordered input chords are indexed by W using U+id. The two possible
    orientations of their displacement slot are a and flip a. -/
theorem repeatedInColour {W : Type} [DecidableEq W] (zero : W) (tail : List W)
    (all : ∀ x,x∈zero::tail) (nd : (zero::tail).Nodup) (a : W→Bool×W)
    (nonzeroSlot : ∀ x,(a x).2≠zero)
    (noReverse : ∀ x y,a x≠flip (a y)) : ∃ x y,x≠y ∧ a x=a y := by
  classical
  apply Classical.byContradiction
  intro h
  have inj : ∀ x,x∈zero::tail → ∀ y,y∈zero::tail → (a x).2=(a y).2 → x=y := by
    intro x _ y _ hp
    cases sameSlot _ _ hp with
    | inr r=>exact False.elim (noReverse x y r)
    | inl r=>
      by_cases e:x=y
      · exact e
      · exact False.elim (h ⟨x,y,e,r⟩)
  have d:=AffineAxis.noDupImage (zero::tail) (fun x=>(a x).2) nd inj
  have sub : ((zero::tail).map (fun x=>(a x).2)) ⊆ tail := by
    intro t ht
    obtain ⟨x,_,rfl⟩:=List.mem_map.mp ht
    exact (List.mem_cons.mp (all (a x).2)).resolve_left (nonzeroSlot x)
  have c:=d.length_le_of_subset sub
  rw [List.length_map,List.length_cons] at c
  omega
#print axioms repeatedInColour
end Colours
