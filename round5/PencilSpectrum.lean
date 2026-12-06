import PencilProjection
import SquareOrthogonal
import PencilPartition
namespace PencilSpectrum
open LinearShift PencilProjection

private theorem totalOne {V : Type} (l : List V) : total l (fun _=>1)=(l.length:Int) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change 1+total l (fun _=>1)=((l.length+1:Nat):Int)
    rw [ih,Int.natCast_succ,Int.add_comm]

private theorem totalMap {V W : Type} (l : List V) (f : V → W) (g : W → Int) :
    total l (g ∘ f)=total (l.map f) g := by simp [total,List.map_map]

private theorem swap {V W : Type} (xs : List V) (ys : List W) (f : V → W → Int) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil => exact (totalZero ys (fun _=>0) (fun _=>rfl)).symm
  | cons x xs ih =>
    change total ys (f x)+total xs _=total ys (fun y=>f x y+total xs (fun z=>f z y))
    rw [linearSum,ih]

/-- The two lists in the partition are the derivative image and its translate.
Their images coincide under any projection that kills all pencil translates.
The character hypotheses describe the ordinary binary character table, and P
is the projected offset. -/
theorem fromAxisPartitions {V W : Type} [DecidableEq W]
    (add : V → V → V) (origin : V) (tail : List V) (zr : ∀ x,add x origin=x)
    (inv : translationSums add (origin::tail)) (w0 : W)
    (project P : V → W) (d tr : V → V → V) (image : V → List V)
    (sq : Int) (size : ((((origin::tail).length):Nat):Int)=sq)
    (chs : List (W → Int)) (num : Int)
    (character : ∀ chi,chi∈chs → ∀ y,chi y * chi y = 1)
    (orth : ∀ y, 1+total chs (fun chi=>chi y)=(if y=w0 then num else 0))
    (balanced : ∀ chi,chi∈chs → total (origin::tail) (chi ∘ project)=0)
    (law : ∀ chi,chi∈chs → ∀ a x,chi (P x)*chi (P (add x a))=chi (project (d a x)))
    (same : ∀ a,a∈tail → ∀ x,project (tr a x)=project x)
    (twice : ∀ a,a∈tail → (((origin::tail).map (d a)).Perm (image a ++ image a)))
    (partition : ∀ a,a∈tail → (origin::tail).Perm (image a ++ (image a).map (tr a))) :
    let ws:=chs.map (fun chi=>total (origin::tail) (chi ∘ P))
    (∀ w,w∈ws → w*w=sq) ∧
    num * total (origin::tail) (fun x=>if P x=w0 then 1 else 0)=sq+ws.sum := by
  let pts:=origin::tail
  let f := fun (chi : W → Int) => chi ∘ P
  constructor
  · intro w hw
    obtain ⟨chi,hchi,rfl⟩:=List.mem_map.mp hw
    apply walshSquare add origin tail (f chi) inv sq
    · calc
        _ = total pts (fun _=>1) := totalCong pts _ _ fun x=>
               by change chi (P x)*chi (P (add x origin))=1;rw [zr];exact character chi hchi (P x)
        _ = _ := (totalOne pts).trans size
    · intro a ha
      have perm:=projectedDerivative pts (image a) (d a) (tr a) project (same a ha) (twice a ha) (partition a ha)
      have mp: total (pts.map (project ∘ d a)) chi = total (pts.map project) chi :=
        SquareOrthogonal.sumPerm (perm.map chi)
      calc
        _ = total pts (chi ∘ (project ∘ d a)) := totalCong pts _ _ fun x=>law chi hchi a x
        _ = total pts (chi ∘ project) := (totalMap pts _ _).trans (mp.trans (totalMap pts _ _).symm)
        _ = _ := balanced chi hchi
  · change num*total pts _=sq+total chs (fun chi=>total pts (f chi))
    rw [← linearLeft]
    calc
      _ = total pts (fun x=>1+total chs (fun chi=>chi (P x))) := totalCong pts _ _ fun x=>by
        rw [orth]
        by_cases h : P x=w0 <;> simp [h]
      _ = total pts (fun _=>1) + total pts (fun x=>total chs (fun chi=>chi (P x))) := linearSum _ _ _
      _ = _ := by rw [swap,totalOne,size];rfl

/-- For a nonzero quotient of dimension r, the domain width m must be even
and at least 2r. -/
theorem feasibleQuotient (m r : Nat) (hm : 0<m) (hr : 0<r) (ws : List Int)
    (len : ws.length+1=2^r) (squares : ∀ w,w∈ws → w*w=(2:Int)^m)
    (fib : Int) (inverse : (2:Int)^r*fib=(2:Int)^m+ws.sum) :
    m%2=0 ∧ 2*r≤m := by
  by_cases even : m%2=0
  · refine ⟨even,?_⟩
    have e : m=2*(m/2) := by omega
    have p := quotientDimension (m/2) r (by omega) hr ws len
        (fun w hw=>(squares w hw).trans (congrArg (fun t=>(2:Int)^t) e)) fib
        (inverse.trans (congrArg (fun t=>(2:Int)^t+ws.sum) e))
    omega
  · have e : m=2*(m/2)+1 := by omega
    have big : 1<2^r := Nat.one_lt_pow (by omega) (by decide)
    cases ws with
    | nil => simp at len;omega
    | cons w ws =>
      exact False.elim (oddWidthNoCharacter (m/2) w ((squares w (.head _)).trans
         (congrArg (fun t=>(2:Int)^t) e)))

/-- Direct statement for a bilinear pencil and a binary quotient character table.
The quotient annihilates each actual displacement B(a,k(a)). No condition on the
permutation status or the polynomial degree of Q is needed. -/
theorem pencilQuotient {V W : Type} [DecidableEq W] (add : V → V → V)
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
    (k : V → V) (kn : ∀ a,a∈tail → k a≠o) (ker : ∀ a,a∈tail → B (k a) a=o)
    (project : V → W) (w0 : W) (chs : List (W → Int)) (num : chs.length+1=2^r)
    (kill : ∀ a,a∈tail → ∀ x,project (add x (B a (k a))) = project x)
    (character : ∀ chi,chi∈chs → ∀ y,chi y * chi y=1)
    (orth : ∀ y,1+total chs (fun chi=>chi y)=(if y=w0 then (2:Int)^r else 0))
    (balanced : ∀ chi,chi∈chs → total (o::tail) (chi ∘ project)=0)
    (hom : ∀ chi,chi∈chs → ∀ x y,chi (project x)*chi (project y)=chi (project (add x y))) :
    m%2=0 ∧ 2*r≤m := by
  let im:=fun a=>(halves a).map (PencilPartition.der add Q a)
  have parts (a : V) (ha : a∈tail) := PencilPartition.axisPartitions add o zr zz A Q B
    al bl br apn a (k a) (fun eq=>List.nodup_cons.mp nd |>.1 (eq ▸ ha))
    (kn a ha) (ker a ha) (o::tail) (halves a) all nd (choose a ha)
  have n : (((o::tail).length):Int)=(2:Int)^m := by rw [size,Int.natCast_pow];rfl
  obtain ⟨sq,eq⟩:=fromAxisPartitions add o tail zr inv w0 project (project ∘ Q)
    (PencilPartition.der add Q) (fun a v=>add v (B a (k a))) im
    ((2:Int)^m) n chs ((2:Int)^r) character orth balanced
    (fun chi hchi a x=>hom chi hchi (Q x) (Q (add x a))) kill
    (fun a ha=>(parts a ha).1) (fun a ha=>(parts a ha).2)
  exact feasibleQuotient m r hm hr _ (by rw [List.length_map];exact num) sq _ eq

#print axioms pencilQuotient

#print axioms fromAxisPartitions
#print axioms feasibleQuotient
end PencilSpectrum
