import LinearShift
import Hyperplanes
namespace RoundSixAlternating
open LinearShift

private theorem constantTotal {V : Type} (l : List V) (c : Int) :
    total l (fun _=>c)=l.length*c := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    change c+total xs (fun _=>c)=((xs.length+1:Nat):Int)*c
    rw [ih,Int.natCast_add,Int.add_mul];simp;omega
private theorem onMembers {V : Type} (l : List V) (f : V→Int) (c : Int)
    (hc : ∀ y,y∈l → f y=c) : total l f=l.length*c := by
  apply Eq.trans _ (constantTotal l c)
  unfold total
  exact congrArg List.sum (List.map_congr_left hc)
private def first (a b c : Nat) : Int := if a<b ∧ a<c then 1 else 0
private theorem triple (a b c : Nat) (h : a≠b ∧ b≠c ∧ c≠a) :
    first a b c + first b c a + first c a b=1 := by
  unfold first;split <;> split <;> split <;> omega

section
variable {V : Type} (add : V→V→V) (o : V) [Std.Associative add] [Std.Commutative add]
variable (zr : ∀ x,add x o=x) (zz : ∀ x,add x x=o)
local infixl:65 " ⊞ " => add
private def amount (vs : List V) (f : V→V→Int) := total vs (fun x=>total vs (f x))
private theorem turn (vs : List V) (inv : translationSums add vs) (f : V→V→Int) :
    amount vs (fun x y=>f y (x⊞y))=amount vs f := by
  unfold amount
  rw [swapSum]
  apply totalCong
  intro y
  rw [show (fun x=>f y (x⊞y))=(fun x=>f y (y⊞x)) from funext (fun x=>congrArg (f y) (Std.Commutative.comm _ _))]
  exact inv y _
private theorem sumAmount (l : List V) (f g : V→V→Int) :
    amount l (fun x y=>f x y+g x y)=amount l f+amount l g := by
  unfold amount
  simp only [linearSum]
include zr zz
theorem twiceRadicalForcesOdd (a : V) (tail : List V) (vs : List V)
    (structureList : vs=o::a::tail) (inv : translationSums add vs)
    (rank : V→Nat) (unique : ∀ x y,rank x=rank y → x=y)
    (b : V→V→Bool) (lin : ∀ x y z,b (x⊞y) z=Bool.xor (b x z) (b y z))
    (sym : ∀ x y,b x y=b y x) (alt : ∀ x,b x x=false)
    (ro : ∀ y,b y o=false) (ra : ∀ y,b y a=false)
    (others : ∀ y,y∈tail → ∃ x,b x y=true)
    (m : Nat) (size : vs.length=2^m) : m%2=1 := by
  let edge := fun x y=> if b x y then (1:Int) else 0
  let mark := fun x y=> if b x y then first (rank x) (rank y) (rank (x⊞y)) else 0
  have cycle (x y : V) : y⊞(x⊞y)=x := by
    rw [show y⊞(x⊞y)=(x⊞y)⊞y from Std.Commutative.comm _ _]
    exact removeTwice add o zr zz x y
  have tri (x y : V) : b y (x⊞y)=b x y := by rw [sym,lin,alt];cases b x y <;> rfl
  have tri' (x y : V) : b (x⊞y) x=b x y := by rw [lin,alt,sym y x];cases b x y <;> rfl
  have other (x y : V) : (x⊞y)⊞x=y := by
    calc
      _ = (y⊞x)⊞x := congrArg (fun z=>z⊞x) (Std.Commutative.comm x y)
      _ = y := removeTwice add o zr zz y x
  have point (x y : V) : edge x y=mark x y+mark y (x⊞y)+mark (x⊞y) x := by
    simp only [edge,mark,tri,tri',cycle,other]
    cases he : b x y with
    | false => simp
    | true =>
      simp only [if_true]
      apply Eq.symm
      apply triple
      refine ⟨fun e=>?_,fun e=>?_,fun e=>?_⟩
      · have z:=unique _ _ e;rw [z,alt] at he;contradiction
      · have z:=unique _ _ e;have hh:=tri x y;rw [←z,alt,he] at hh;contradiction
      · have z:=unique _ _ e;have hh:=tri' x y;rw [z,alt,he] at hh;contradiction
  have three : amount vs edge=3*amount vs mark := by
    calc
      _ = amount vs (fun x y=>mark x y+mark y (x⊞y)+mark (x⊞y) x) :=
            totalCong vs _ _ (fun x=>totalCong vs _ _ (point x))
      _ = amount vs mark+amount vs (fun x y=>mark y (x⊞y))+amount vs (fun x y=>mark (x⊞y) x) := by rw [sumAmount,sumAmount]
      _ = _ := by
        have h:=turn add vs inv (fun x y=>mark y (x⊞y))
        change amount vs (fun x y=>mark (x⊞y) (y⊞(x⊞y)))=_ at h
        simp only [cycle] at h
        rw [h,turn add vs inv];omega
  have row (y : V) (hy : y∈tail) : total vs (fun x=>2*edge x y)=(vs.length:Int) := by
    obtain ⟨t,bt⟩:=others y hy
    have point' (x : V) : edge x y+edge (t⊞x) y=1 := by simp only [edge,lin,bt];cases b x y <;> decide
    have e:=totalCong vs _ _ point'
    rw [linearSum,inv t (fun x=>edge x y),constantTotal] at e
    rw [linearLeft];omega
  have n : 2*amount vs edge=(tail.length:Int)*(vs.length:Int) := by
    unfold amount
    rw [swapSum,←linearLeft]
    have w : (fun y=>2*total vs (fun x=>edge x y))=(fun y=>total vs (fun x=>2*edge x y)) :=
       funext fun y=>(linearLeft _ _ _).symm
    rw [w]
    conv => lhs; arg 1; rw [structureList]
    change total vs (fun x=>2*edge x o)+(total vs (fun x=>2*edge x a)+total tail _) = _
    rw [totalZero _ _ (fun x=>by simp [edge,ro]),totalZero _ _ (fun x=>by simp [edge,ra]),onMembers tail _ _ row];omega
  have modpow (s : Nat) : ((2^(2*s):Nat):Int)%3=1 := by
    induction s with
    | zero => decide
    | succ s ih =>
      rw [show 2*(s+1)=2*s+2 from by omega,Nat.pow_add,Int.natCast_mul,Int.mul_emod]
      simp at ih ⊢;omega
  apply Classical.byContradiction
  intro hn
  have eq : m=2*(m/2) := by omega
  have zzmod:=modpow (m/2)
  rw [←eq,←size] at zzmod
  have len : tail.length+2=vs.length := by rw [structureList];simp
  have a3 : (tail.length:Int)%3=2 := by omega
  have b3 : ((tail.length:Int)*(vs.length:Int))%3=2 := by rw [Int.mul_emod,a3,zzmod];decide
  rw [←n,three] at b3
  omega
end
#print axioms twiceRadicalForcesOdd
end RoundSixAlternating
