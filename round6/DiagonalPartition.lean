import Diagonal
import PencilSpectrum
namespace RoundSixPartition
open RoundFive PencilPartition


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
include zr zz
private theorem chord (Q : V→V) (a u v : V) :
    dd add Q u a (u ⊞ v) = der add Q a u ⊞ der add Q a v := by
  unfold dd four der
  rw [AffineAxis.tail add zero zr zz,AffineAxis.cancelPair add zero zr zz,
      show a ⊞ v=v ⊞ a from Std.Commutative.comm _ _]
  ac_rfl

/-- Partition for the diagonal offset after adding the quadratic function B(x,x). -/
theorem diagonalPartitions (A Q : V → V) (B : V → V → V)
    (al : ∀ u v,A (u ⊞ v)=A u ⊞ A v)
    (bl : ∀ u v w,B (u ⊞ v) w=B u w ⊞ B v w)
    (br : ∀ u v w,B u (v ⊞ w)=B u v ⊞ B u w)
    (h : graphAPN add zero (row add A B Q)) (a : V) (ha : a≠zero)
    (points half : List V) (all : ∀ x,x∈points) (np : points.Nodup)
    (choose : points.Perm (half++half.map (fun x=>x ⊞ a))) :
    let d:=der add (fun x=>B x x ⊞ Q x) a
    let im:=half.map d
    (points.map d).Perm (im++im) ∧ points.Perm (im++im.map (fun v=>v ⊞ B a a)) := by
  let G:=fun x=>B x x ⊞ Q x
  let d:=der add G a
  let c:=B a a
  have hn:=(List.nodup_append.mp (choose.nodup np))
  have trail (x y : V) : (x ⊞ y) ⊞ y=x := by
    calc
      _ = x ⊞ (y ⊞ y) := Std.Associative.assoc _ _ _
      _ = x := by rw [zz,zr]
  have trans : ∀ x,d (x ⊞ a)=d x := by
    intro x
    change G (x ⊞ a) ⊞ G ((x ⊞ a) ⊞ a)=G x ⊞ G (x ⊞ a)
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
    apply (RoundSix.diagObstructions add zero zr zz A Q B al bl br h a (u ⊞ v) u ha).2 nz na
    rw [chord add zero zr zz]
    change d u ⊞ d v=zero
    rw [e,zz]
  have disjoint : ∀ u v, d u ≠ d v ⊞ c := by
    intro u v e
    apply (RoundSix.diagObstructions add zero zr zz A Q B al bl br h a (u ⊞ v) u ha).1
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
#print axioms diagonalPartitions
open PencilSpectrum LinearShift
theorem diagonalQuotient {V W : Type} [DecidableEq W] (add : V → V → V)
    [Std.Associative add] [Std.Commutative add] (o : V) (zr : ∀ x,add x o=x)
    (zz : ∀ x,add x x=o) (A Q : V → V) (B : V → V → V)
    (al : ∀ u v,A (add u v)=add (A u) (A v))
    (bl : ∀ u v w,B (add u v) w=add (B u w) (B v w))
    (br : ∀ u v w,B u (add v w)=add (B u v) (B u w))
    (apn : RoundFive.graphAPN add o (RoundFive.row add A B Q))
    (m r : Nat) (hm : 0<m) (hr : 0<r) (tail : List V) (all : ∀ x,x∈o::tail)
    (nd : (o::tail).Nodup) (size : (o::tail).length=2^m)
    (inv : translationSums add (o::tail)) (halves : V → List V)
    (choose : ∀ a,a∈tail → (o::tail).Perm (halves a ++ (halves a).map (fun x=>add x a)))
    (project : V → W) (w0 : W) (chs : List (W → Int)) (num : chs.length+1=2^r)
    (kill : ∀ a,a∈tail → ∀ x,project (add x (B a a)) = project x)
    (character : ∀ chi,chi∈chs → ∀ y,chi y * chi y=1)
    (orth : ∀ y,1+total chs (fun chi=>chi y)=(if y=w0 then (2:Int)^r else 0))
    (balanced : ∀ chi,chi∈chs → total (o::tail) (chi ∘ project)=0)
    (hom : ∀ chi,chi∈chs → ∀ x y,chi (project x)*chi (project y)=chi (project (add x y))) :
    m%2=0 ∧ 2*r≤m := by
  let G:=fun x=>add (B x x) (Q x)
  let im:=fun a=>(halves a).map (PencilPartition.der add G a)
  have parts (a : V) (ha : a∈tail) := diagonalPartitions add o zr zz A Q B
    al bl br apn a (fun eq=>List.nodup_cons.mp nd |>.1 (eq ▸ ha))
    (o::tail) (halves a) all nd (choose a ha)
  have n : (((o::tail).length):Int)=(2:Int)^m := by rw [size,Int.natCast_pow];rfl
  obtain ⟨sq,eq⟩:=fromAxisPartitions add o tail zr inv w0 project (project ∘ G)
    (PencilPartition.der add G) (fun a v=>add v (B a a)) im
    ((2:Int)^m) n chs ((2:Int)^r) character orth balanced
    (fun chi hchi a x=>hom chi hchi (G x) (G (add x a))) kill
    (fun a ha=>(parts a ha).1) (fun a ha=>(parts a ha).2)
  exact feasibleQuotient m r hm hr _ (by rw [List.length_map];exact num) sq _ eq

#print axioms diagonalQuotient
end RoundSixPartition
