import Butterfly
import SquareOrthogonal
import AffineAxis
open LinearShift SquareOrthogonal
namespace ShiftGraph
theorem permOfInj {V : Type} (ls : List V) (all : ∀ x,x∈ls) (nd : ls.Nodup) (f : V→V)
    (inj : ∀ u v,f u=f v → u=v) : (ls.map f).Perm ls := by
  have d:=AffineAxis.noDupImage ls f nd (fun u _ v _=>inj u v)
  apply (List.perm_ext_iff_of_nodup d nd).mpr
  intro a
  constructor
  · intro _;exact all a
  · intro _
    classical
    apply Classical.byContradiction
    intro missing
    have extra : (a::ls.map f).Nodup := List.nodup_cons.mpr ⟨missing,d⟩
    have len:=extra.length_le_of_subset (l₂:=ls) (fun {x} _=>all x)
    rw [List.length_cons,List.length_map] at len
    omega
variable {V : Type} [DecidableEq V] (add : V→V→V) (zero : V)
variable [Std.Associative add] [Std.Commutative add]
local infixl:65 " ⊞ " => add
theorem fromGraph (zr : ∀ x, add x zero=x) (zz : ∀ x,add x x=zero)
    (ls : List V) (all : ∀ x,x∈ls) (nd : ls.Nodup) (sumInv : translationSums add ls)
    (T invT P Q : V→V) (tlin : ∀ x y,T (x ⊞ y)=T x ⊞ T y)
    (ilin : ∀ x y,invT (x ⊞ y)=invT x ⊞ invT y)
    (ti : ∀ s,T (invT s)=s) (it : ∀ c,invT (T c)=c)
    (chi : V→Int) (ch : ∀ x y,chi (x ⊞ y)=chi x*chi y)
    (sign : ∀ x,chi x*chi x=1) (balance : total ls chi=0)
    (sid : ButterflyFour.sidonRows add (ButterflyFour.row add P T Q))
    (a : V) (ha : a≠zero) :
    ac add ls (fun y=>chi (P y)) (T a)*ac add ls (fun y=>chi (Q y)) a=0 ∧
    ac add ls (fun y=>chi (P y)) (T a ⊞ invT a)*ac add ls (fun y=>chi (Q y)) a=0 := by
  let S:=fun x=>T x ⊞ invT x
  let H:=fun s v=>ButterflyFour.row add P T Q (v ⊞ s) (invT s)
  let M:=LinearShift.mat add T S (fun y=>chi (P y)) (fun y=>chi (Q y))
  have sm (s v : V) : M s v=chi (H s v) := by
    unfold M LinearShift.mat H ButterflyFour.row S
    rw [ch,tlin]
    have e : invT s ⊞ (T v ⊞ T s)=T v ⊞ (T s ⊞ invT s) := by ac_rfl
    rw [e]
  have distinct (s t : V) (h : s≠t) : invT s≠invT t := by
    intro e;apply h;exact (ti s).symm.trans ((congrArg T e).trans (ti t))
  have per (s t : V) (ds : s≠t) :
      (ls.map (fun v=>H s v ⊞ H t v)).Perm ls := by
    apply permOfInj ls all nd _
    intro u v eq
    apply ButterflyFour.alignedDifferenceInjective add zero zr zz P T Q sid (invT s) (invT t) (distinct _ _ ds) u v
    simpa only [ti] using eq
  have rowDot (s t : V) (h : s≠t) : dot ls (M s) (M t)=0 := by
    calc
      _ = dot ls (fun v=>chi (H s v)) (fun v=>chi (H t v)) :=
        totalCong _ _ _ (fun v=>by rw [sm,sm])
      _ = 0 := orthFromDifferences ls add H chi balance ch per s t h
  have diag (x : V) : dot ls (M x) (M x)=dot ls (fun s=>M s x) (fun s=>M s x) :=
    totalCong _ _ _ (fun y=>by change M x y*M x y=M y x*M y x; rw [sm x y,sm y x,sign,sign])
  have Slinear (x y : V) : S (x ⊞ y)=S x ⊞ S y := by unfold S;rw [tlin,ilin];ac_rfl
  have onto (c : V) : ∃ s,T s ⊞ S s=c := by
    exact ⟨T c,(AffineAxis.tail add zero zr zz (T (T c)) (invT (T c))).trans (it c)⟩
  constructor
  · apply colAC add ls zero zr zz sumInv T S _ _ tlin Slinear onto _ a ha
    intro v b hb
    have neq : v≠v ⊞ b := by
      intro e;apply hb
      have h:=congrArg (fun z=>v ⊞ z) e
      change v ⊞ v=v ⊞ (v ⊞ b) at h
      rw [zz,AffineAxis.tail add zero zr zz] at h;exact h.symm
    exact columns ls all M diag rowDot v (v ⊞ b) neq
  · apply rowAC add ls zero zr zz sumInv T S _ _ tlin Slinear onto _ a ha
    intro s b hb
    apply rowDot
    intro e;apply hb
    have h:=congrArg (fun z=>s ⊞ z) e
    change s ⊞ s=s ⊞ (s ⊞ b) at h
    rw [zz,AffineAxis.tail add zero zr zz] at h;exact h.symm
#print axioms fromGraph
end ShiftGraph
