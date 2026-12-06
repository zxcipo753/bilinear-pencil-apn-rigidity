import AffineAxis
import BilinearAxis
namespace PencilPartition
open RoundFive

private theorem fullPerm {V : Type} (l p : List V) (all : ∀ x,x∈p)
    (nd : l.Nodup) (np : p.Nodup) (size : l.length=p.length) : l.Perm p := by
  apply (List.perm_ext_iff_of_nodup nd np).mpr
  intro a
  constructor
  · intro _; exact all a
  · intro _
    apply Classical.byContradiction
    intro missing
    have one := (List.nodup_cons.mpr (And.intro missing nd)).length_le_of_subset (l₂:=p)
      (fun {x} _ => all x)
    simp only [List.length_cons,size] at one
    omega

section
variable {V : Type} (add : V → V → V) (zero : V)
variable [Std.Associative add] [Std.Commutative add]
variable (zr : ∀ x,add x zero=x) (zz : ∀ x,add x x=zero)
local infixl:65 " ⊞ " => add
def der (Q : V→V) (a x : V) := Q x ⊞ Q (x ⊞ a)
include zr zz
private theorem chord (Q : V→V) (a u v : V) :
    dd add Q u a (u ⊞ v) = der add Q a u ⊞ der add Q a v := by
  unfold dd four der
  rw [AffineAxis.tail add zero zr zz,AffineAxis.cancelPair add zero zr zz,
      show a ⊞ v=v ⊞ a from Std.Commutative.comm _ _]
  ac_rfl

/-- The two actual derivative images for rows 0 and k partition the full output.
The arbitrary list half chooses one input per pair (y,y+a). -/
theorem axisPartitions (A Q : V → V) (B : V → V → V)
    (al : ∀ u v, A (u ⊞ v) = A u ⊞ A v)
    (bl : ∀ u v w, B (u ⊞ v) w = B u w ⊞ B v w)
    (br : ∀ u v w, B u (v ⊞ w) = B u v ⊞ B u w)
    (h : graphAPN add zero (row add A B Q)) (a k : V) (ha : a≠zero) (hk : k≠zero)
    (ker : B k a=zero) (points half : List V) (all : ∀ x,x∈points) (np : points.Nodup)
    (choose : points.Perm (half++half.map (fun x=>x ⊞ a))) :
    let d:=der add Q a
    let im:=half.map d
    (points.map d).Perm (im++im) ∧ points.Perm (im++im.map (fun v=>v ⊞ B a k)) := by
  let d:=der add Q a
  let c:=B a k
  have hn:=(List.nodup_append.mp (choose.nodup np))
  have trail (x y : V) : (x ⊞ y) ⊞ y=x := by
    calc
      _ = x ⊞ (y ⊞ y) := Std.Associative.assoc _ _ _
      _ = x := by rw [zz,zr]
  have trans : ∀ x,d (x ⊞ a)=d x := by
    intro x
    change Q (x ⊞ a) ⊞ Q ((x ⊞ a) ⊞ a)=Q x ⊞ Q (x ⊞ a)
    rw [trail];exact Std.Commutative.comm _ _
  have inj : ∀ u,u∈half → ∀ v,v∈half → d u=d v → u=v := by
    intro u hu v hv e
    apply Classical.byContradiction
    intro ne
    have nz : u ⊞ v ≠zero := fun z=>ne ((RoundFive.cancelEq add zero zr zz _ _).mp z)
    have na : a≠u ⊞ v := by
      intro eq
      have member : v∈half.map (fun x=>x ⊞ a) := List.mem_map.mpr ⟨u,hu,by rw [eq,AffineAxis.tail add zero zr zz]⟩
      exact hn.2.2 v hv v member rfl
    apply BilinearAxis.offsetAPN add zero zr zz A Q B al bl br h ha nz na u
    rw [chord add zero zr zz]
    change d u ⊞ d v=zero
    rw [e,zz]
  have disjoint : ∀ u v, d u ≠ d v ⊞ c := by
    intro u v e
    apply BilinearAxis.forbiddenTranslate add zero zr zz A Q B al bl br h ha hk ker (u ⊞ v) u
    rw [chord add zero zr zz]
    change d u ⊞ d v=c
    rw [e,show (d v ⊞ c) ⊞ d v=d v ⊞ (d v ⊞ c) from Std.Commutative.comm _ _,
        AffineAxis.tail add zero zr zz]
  have ni:=(AffineAxis.noDupImage half d hn.1 inj)
  constructor
  · have t:=choose.map d
    simp only [List.map_append,List.map_map] at t
    have st : d ∘ (fun x=>x ⊞ a)=d := funext trans
    rw [st] at t
    exact t
  · apply List.Perm.symm
    refine fullPerm _ _ all ?_ np ?_
    · apply List.nodup_append.mpr
      refine ⟨ni,AffineAxis.noDupImage _ _ ni (fun u _ v _ eq=>?_),?_⟩
      · have eq':=congrArg (fun x=>x ⊞ c) eq
        change (u ⊞ c) ⊞ c=(v ⊞ c) ⊞ c at eq'
        rwa [trail,trail] at eq'
      · intro u hu v hv eq
        obtain ⟨y,_,hy⟩:=List.mem_map.mp hu
        obtain ⟨v',hv',hvh⟩:=List.mem_map.mp hv
        obtain ⟨z,_,hz⟩:=List.mem_map.mp hv'
        exact disjoint y z (hy.trans (eq.trans (hvh.symm.trans (congrArg (fun t=>t ⊞ c) hz.symm))))
    · have len:=choose.length_eq
      simp only [List.length_append,List.length_map] at len ⊢
      exact len.symm
end
#print axioms axisPartitions
end PencilPartition
