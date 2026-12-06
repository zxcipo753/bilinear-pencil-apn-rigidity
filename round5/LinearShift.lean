import Init
namespace LinearShift
variable {V : Type}
def total (l : List V) (f : V → Int) : Int := (l.map f).sum
theorem linearRight (l : List V) (f : V → Int) (k : Int) : total l (fun v => f v*k) = total l f*k := by
  induction l with
  | nil => exact (Int.zero_mul k).symm
  | cons x s ih => change f x*k + total s _ = (f x+total s f)*k; rw [ih,Int.add_mul]
theorem linearLeft (l : List V) (k : Int) (f : V → Int) : total l (fun v => k*f v)=k*total l f := by
  induction l with
  | nil => exact (Int.mul_zero k).symm
  | cons x s ih => change k*f x + total s _ = k*(f x+total s f); rw [ih,Int.mul_add]
theorem linearSum (l : List V) (f g : V → Int) : total l (fun v => f v+g v)=total l f+total l g := by
  induction l with
  | nil => rfl
  | cons x s ih => change f x+g x+total s _ = f x+total s f+(g x+total s g); rw [ih]; omega
theorem swapSum (l s : List V) (f : V → V → Int) :
    total l (fun x=>total s (f x)) = total s (fun y=>total l (fun x=>f x y)) := by
  induction l with
  | nil =>
    change 0=total s (fun _=>0)
    induction s with
    | nil => rfl
    | cons z zs ih => change 0=0+total zs (fun _=>0); rw [←ih]; rfl
  | cons x xs ih =>
    change total s (f x)+total xs _ = total s (fun y=>f x y+total xs (fun z=>f z y))
    rw [linearSum, ih]
theorem totalCong (l : List V) (f g : V → Int) (h : ∀ x,f x=g x) : total l f=total l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => change f x+total xs f=g x+total xs g; rw [h x,ih]
theorem totalZero (l : List V) (f : V → Int) (h : ∀ x,f x=0) : total l f=0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => change f x+total xs f=0;rw [h x,ih];rfl

variable (plus : V → V → V) (l : List V)
local infixl:65 " ⊞ " => plus
def deriv (p : V → Int) (a x : V) := p x*p (x ⊞ a)
def ac (p : V → Int) (a : V) := total l (deriv plus p a)
def translationSums := ∀ u : V, ∀ f : V→Int, total l (fun x=>f (u ⊞ x))=total l f

/-- Summing a whole family of zero correlations separates the two factors. -/
theorem productZero (inv : translationSums plus l) (T : V→V) (p q : V→Int)
   (h : ∀ c, total l (fun y => p (T y ⊞ c) * q y)=0) : total l p * total l q=0 := by
  have inner (y : V) : total l (fun c => p (T y ⊞ c)*q y)=total l p*q y := by
    rw [linearRight,inv]
  calc
    total l p*total l q = total l (fun y=>total l p*q y) := (linearLeft _ _ _).symm
    _ = total l (fun y=>total l (fun c=> p (T y ⊞ c)*q y)) := totalCong _ _ _ fun y=>(inner y).symm
    _ = total l (fun c=>total l (fun y=> p (T y ⊞ c)*q y)) := swapSum l l _
    _ = 0 := totalZero _ _ h

theorem totalAC (inv : translationSums plus l) (f : V→Int) :
    total l (ac plus l f)=total l f * total l f := by
  calc
    _ = total l (fun x=>total l (fun a=>f x * f (x ⊞ a))) := swapSum l l _
    _ = total l (fun x=>f x*total l f) := totalCong _ _ _ (fun x=> by rw [linearLeft,inv])
    _ = _ := linearRight _ _ _

section
variable [Std.Associative plus] [Std.Commutative plus] (zero : V)
variable (zr : ∀ x : V,plus x zero=x) (zz : ∀ x : V,plus x x=zero)
def mat (T S : V→V) (p q : V→Int) (s v : V) := p (T v ⊞ S s)*q (v ⊞ s)
def rowOrth (h : V→V→Int) := ∀ s a, a≠zero → total l (fun v=>h s v*h (s ⊞ a) v)=0
def colOrth (h : V→V→Int) := ∀ v a, a≠zero → total l (fun s=>h s v*h s (v ⊞ a))=0
include zr zz
theorem removeTwice (x y : V) : (x ⊞ y) ⊞ y=x :=
  (Std.Associative.assoc _ _ _).trans ((congrArg (plus x) (zz y)).trans (zr x))
omit zr zz l [Std.Associative plus] [Std.Commutative plus] in
theorem productFour (a b c d : Int) : a*b*(c*d) = (a*c)*(b*d) := by ac_rfl
/-- T and S are the two input slopes. For S=T+T⁻¹ their sum is invertible. -/
theorem rowAC (inv : translationSums plus l) (T S : V→V) (p q : V→Int)
   (tlin : ∀ u v,T (u ⊞ v)=T u ⊞ T v) (slin : ∀ u v,S (u ⊞ v)=S u ⊞ S v)
   (onto : ∀ c, ∃ s,T s ⊞ S s=c) (orth : rowOrth plus l zero (mat plus T S p q))
   (a : V) (ha : a≠zero) : ac plus l p (S a) * ac plus l q a = 0 := by
  apply productZero plus l inv T (deriv plus p (S a)) (deriv plus q a)
  intro c
  obtain ⟨s,eq⟩:=onto c
  let H:=mat plus T S p q
  have point (y : V) : H s (s ⊞ y)*H (s ⊞ a) (s ⊞ y)=
      deriv plus p (S a) (T y ⊞ c)*deriv plus q a y := by
    have t : T (s ⊞ y) ⊞ S s=T y ⊞ c := by rw [tlin,←eq]; ac_rfl
    have g : T (s ⊞ y) ⊞ S (s ⊞ a)=(T y ⊞ c) ⊞ S a := by rw [slin,←t]; ac_rfl
    have r : (s ⊞ y) ⊞ s=y := by rw [show plus s y=plus y s from Std.Commutative.comm _ _];exact removeTwice plus zero zr zz _ _
    have h : (s ⊞ y) ⊞ (s ⊞ a)=y ⊞ a := by exact ((Std.Associative.assoc (s ⊞ y) s a).symm).trans (congrArg (fun v=>v ⊞ a) r)
    unfold H mat deriv
    rw [t,g,r,h,productFour]
  calc
    _ = total l (fun y=>H s (s ⊞ y)*H (s ⊞ a) (s ⊞ y)) := totalCong _ _ _ fun y=>(point y).symm
    _ = total l (fun v=>H s v*H (s ⊞ a) v) := inv s (fun v=>H s v*H (s ⊞ a) v)
    _ = 0 := orth s a ha
theorem colAC (inv : translationSums plus l) (T S : V→V) (p q : V→Int)
   (tlin : ∀ u v,T (u ⊞ v)=T u ⊞ T v) (slin : ∀ u v,S (u ⊞ v)=S u ⊞ S v)
   (onto : ∀ c, ∃ s,T s ⊞ S s=c) (orth : colOrth plus l zero (mat plus T S p q))
   (a : V) (ha : a≠zero) : ac plus l p (T a) * ac plus l q a = 0 := by
  apply rowAC plus l zero zr zz inv S T p q slin tlin _ _ a ha
  · intro c;obtain ⟨s,h⟩:=onto c;exact ⟨s,(Std.Commutative.comm _ _).trans h⟩
  · intro s u hu
    calc
      _ = total l (fun v=>mat plus T S p q v s*mat plus T S p q v (s ⊞ u)) :=
        totalCong _ _ _ (fun v=>by
          have symm (a b : V) : plus a b=plus b a := Std.Commutative.comm _ _
          unfold mat; rw [symm (S v) (T s),symm (S v) (T (s ⊞ u)),symm v s,symm v (s ⊞ u)])
      _ = 0 := orth s u hu
end
section
variable [Std.Associative plus] [Std.Commutative plus]
theorem affineAlignedAC (inv : translationSums plus l) (B : V→V) (d : V) (f g e sig : V→Int)
    (linB : ∀ x a, B (plus x a)=plus (B x) (B a))
    (invB : ∀ r : V→Int, total l (fun x=>r (B x))=total l r)
    (align : ∀ y, g y=f (plus d (B y)) * e y)
    (character : ∀ a y,e y*e (plus y a)=sig a) (a : V) :
    ac plus l g a=ac plus l f (B a)*sig a := by
  have pt (x : V) : deriv plus g a x=deriv plus f (B a) (plus d (B x))*sig a := by
    unfold deriv
    rw [align,align,linB,←character a x]
    have asso : plus d (plus (B x) (B a))=plus (plus d (B x)) (B a) :=
      (Std.Associative.assoc _ _ _).symm
    rw [asso]; ac_rfl
  calc
    _ = total l (fun x=>deriv plus f (B a) (plus d (B x))*sig a) := totalCong _ _ _ pt
    _ = total l (fun x=>deriv plus f (B a) (plus d (B x)))*sig a := linearRight _ _ _
    _ = ac plus l f (B a)*sig a := by
      rw [invB (fun y=>deriv plus f (B a) (plus d y)),inv]
      rfl
end

/-- A balanced sign function has a nonzero autocorrelation away from zero. -/
theorem balancedCannotAlign (zero : V) (tail : List V) (nonzero : ∀ y, y∈tail → y≠zero)
    (inv : translationSums plus (zero::tail)) (B : V→V)
    (onto : ∀ b,b≠zero → ∃ a, a≠zero ∧ B a=b) (f g sig : V→Int)
    (balanced : total (zero::tail) f=0) (positive : ac plus (zero::tail) f zero≠0)
    (signs : ∀ a,sig a≠0)
    (product : ∀ a,a≠zero → ac plus (zero::tail) f (B a)*ac plus (zero::tail) g a=0)
    (aligned : ∀ a,ac plus (zero::tail) g a=ac plus (zero::tail) f (B a)*sig a) : False := by
  have away (b : V) (hb : b≠zero) : ac plus (zero::tail) f b=0 := by
    obtain ⟨a,ha,hb'⟩:=onto b hb
    have v:=product a ha
    rw [aligned a,hb'] at v
    cases Int.mul_eq_zero.mp v with
    | inl h => exact h
    | inr h =>
      cases Int.mul_eq_zero.mp h with
      | inl h => exact h
      | inr h => exact False.elim (signs a h)
  have small (xs : List V) (h : ∀ x,x∈xs → x≠zero) :
      total xs (ac plus (zero::tail) f)=0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ac plus (zero::tail) f x+total xs _=0
      rw [away x (h x (.head _)), ih (fun t ht=>h t (.tail _ ht))]; rfl
  have all:=totalAC plus (zero::tail) inv f
  rw [balanced] at all
  change ac plus (zero::tail) f zero + total tail (ac plus (zero::tail) f)=0 at all
  rw [small _ nonzero,Int.add_zero] at all
  exact positive all
#print axioms affineAlignedAC
#print axioms balancedCannotAlign
#print axioms rowAC
#print axioms colAC
#print axioms totalAC
end LinearShift
