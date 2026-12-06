import Init
namespace FlatFibre
def distinct {X : Type} (a b c d : X) := a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d
def noFlat {X Y : Type} (sx : X→X→X→X→Prop) (sy : Y→Y→Y→Y→Prop) (f : X→Y) :=
 ∀ a b c d,distinct a b c d → sx a b c d → ¬sy (f a) (f b) (f c) (f d)
/-- Input and output affine embeddings preserve zero sums of four points. -/
theorem restriction {V W U T : Type} (u : U→V) (t : T→W) (f : V→W) (g : U→T)
 (v0 : V→V→V→V→Prop) (w0 : W→W→W→W→Prop) (u0 : U→U→U→U→Prop) (t0 : T→T→T→T→Prop)
 (iu : ∀ x y,u x=u y → x=y)
 (av : ∀ a b c d,u0 a b c d → v0 (u a) (u b) (u c) (u d))
 (aw : ∀ a b c d,t0 a b c d → w0 (t a) (t b) (t c) (t d))
 (comm : ∀ x,f (u x)=t (g x)) (sid : noFlat v0 w0 f) : noFlat u0 t0 g := by
 intro a b c d di low high
 obtain ⟨ab,ac,ad,bc,bd,cd⟩:=di
 apply sid (u a) (u b) (u c) (u d)
   ⟨fun e=>ab (iu _ _ e),fun e=>ac (iu _ _ e),fun e=>ad (iu _ _ e),
    fun e=>bc (iu _ _ e),fun e=>bd (iu _ _ e),fun e=>cd (iu _ _ e)⟩ (av _ _ _ _ low)
 rw [comm,comm,comm,comm]
 exact aw _ _ _ _ high
#print axioms restriction
end FlatFibre
