import ButterflyExact
namespace RoundSixTransport
open RoundFive
section
variable {V : Type} (add : V→V→V) (o : V) [Std.Associative add] [Std.Commutative add]
variable (zr : ∀ x,add x o=x) (zz : ∀ x,add x x=o)
local infixl:65 " ⊞ " => add
include zr zz
theorem affineFour (M : V→V) (l : ∀ u v,M (u⊞v)=M u⊞M v) (q c : V→V)
    (t : V) (rep : ∀ x,q x=c x⊞(M x⊞t)) (x a b : V) :
    dd add q x a b=dd add c x a b := by
  unfold dd four
  simp only [rep,l]
  calc
    _ = (((c x⊞c (x⊞a))⊞c (x⊞b))⊞c ((x⊞a)⊞b)) ⊞
      ((M x⊞M x)⊞((M x⊞M x)⊞((M a⊞M a)⊞((M b⊞M b)⊞((t⊞t)⊞(t⊞t)))))) := by ac_rfl
    _ = _ := by simp only [zz,zr]

/-- Transport through a common change of input coordinates and an independently
chosen output map. The hypotheses on the offsets allow affine normalization. -/
theorem transportCollision (p s : V→V) (bp bc : V→V→V) (q qc : V→V)
    (P : V→V) (S : V→V) (lp : ∀ u v,P (u⊞v)=P u⊞P v)
    (ls : ∀ u v,S (u⊞v)=S u⊞S v) (cover : ∀ y,∃ x,P x=y)
    (pzero : P o=o) (blp : ∀ u v w,bp (u⊞v) w=bp u w⊞bp v w)
    (brp : ∀ u v w,bp u (v⊞w)=bp u v⊞bp u w)
    (blc : ∀ u v w,bc (u⊞v) w=bc u w⊞bc v w)
    (brc : ∀ u v w,bc u (v⊞w)=bc u v⊞bc u w)
    (ap : ∀ u v,p (u⊞v)=p u⊞p v) (as' : ∀ u v,s (u⊞v)=s u⊞s v)
    (tensor : ∀ u v,bp u v=S (bc (P u) (P v)))
    (offset : ∀ x a b,dd add q x a b=S (dd add qc (P x) (P a) (P b)))
    (good : graphAPN add o (row add p bp q)) : graphAPN add o (row add s bc qc) := by
  apply (bilinearExact add o zr zz s qc bc as' blc brc).mpr
  intro a b c d distinct bad
  obtain ⟨a',rfl⟩:=cover a;obtain ⟨b',rfl⟩:=cover b;obtain ⟨c',rfl⟩:=cover c;obtain ⟨d',rfl⟩:=cover d
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩:=bad
  obtain ⟨x',rfl⟩:=cover x;obtain ⟨y',rfl⟩:=cover y
  let push := fun z : V×V => (P z.1,P z.2)
  have dt : independent o a' b' c' d' := by
    obtain ⟨hn,hm,hd⟩:=distinct
    refine ⟨fun e=>hn ?_,fun e=>hm ?_,fun e=>hd (congrArg push e)⟩ <;>
      simpa [push,pzero] using congrArg push e
  apply (bilinearExact add o zr zz p q bp ap blp brp).mp good a' b' c' d' dt
  exact ⟨⟨x',by rw [offset,hx,ls,tensor,tensor]⟩,⟨y',by rw [offset,hy,ls,tensor,tensor]⟩⟩

omit zr zz [Std.Associative add] [Std.Commutative add] in
theorem composeFour (P S q : V→V) (lp : ∀ u v,P (u⊞v)=P u⊞P v)
    (ls : ∀ u v,S (u⊞v)=S u⊞S v) (x a b : V) :
    dd add (fun t=>S (q (P t))) x a b=S (dd add q (P x) (P a) (P b)) := by
  unfold dd four
  simp only [lp,ls]
end
#print axioms affineFour
#print axioms transportCollision
#print axioms composeFour
end RoundSixTransport
