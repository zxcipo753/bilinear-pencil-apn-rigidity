import ScalarDiagonal
namespace RoundSixScalar
open LinearShift RoundSixPartition
def character (x : Bool) : Int := if x then -1 else 1
private theorem signProduct (x y : Bool) :
    character x * character y = character (Bool.xor x y) := by cases x <;> cases y <;> decide

/-- Every nonzero output functional sees the pencil diagonal in an APN pencil, in
both parities of the half-width. The lists specify a finite binary vector space,
the row-normal certificate, and a transversal of each translation by a nonzero vector. -/
theorem allWidthDiagonalDetected {V D : Type} (add : V→V→V) (o : V)
    [Std.Associative add] [Std.Commutative add] (zr : ∀ x,add x o=x) (zz : ∀ x,add x x=o)
    (A Q : V→V) (B : V→V→V) (al : ∀ x y,A (add x y)=add (A x) (A y))
    (l : ∀ u v w,B (add u v) w=add (B u w) (B v w))
    (r : ∀ u v w,B u (add v w)=add (B u v) (B u w))
    (eval : D→V→Bool) (el : ∀ d x y,eval d (add x y)=Bool.xor (eval d x) (eval d y))
    (normal : V→D) (a : V) (d : D) (matchNormal : normal a=d)
    (zeroRad : ∀ x,eval d (B x o)=false) (oneRad : ∀ x,eval (normal a) (B x a)=false)
    (sole : ∀ y,y≠o → (∀ x,eval d (B x y)=false) → d=normal y)
    (inj : ∀ y,y≠o → normal y=normal a → y=a)
    (tail : List V) (other : ∀ y,y∈tail → y≠o ∧ y≠a)
    (inv : translationSums add (o::a::tail)) (rank : V→Nat) (dist : ∀ x y,rank x=rank y → x=y)
    (m : Nat) (hm : 0<m) (size : (o::a::tail).length=2^m)
    (active : ∃ t,eval d t=true) (pts : ∀ x,x∈o::a::tail) (nd : (o::a::tail).Nodup)
    (half : V→List V) (choose : ∀ s,s∈a::tail → (o::a::tail).Perm (half s ++ (half s).map (fun x=>add x s)))
    (apn : RoundFive.graphAPN add o (RoundFive.row add A B Q)) : ∃ x,eval d (B x x)=true := by
  by_cases even : m%2=0
  · exact evenDiagonalDetected add o zr zz B l r eval el normal a d matchNormal zeroRad oneRad sole inj
       tail other inv rank dist m size even
  · apply Classical.byContradiction
    intro h
    let p:=eval d
    have killed (x : V) : eval d (B x x)=false := by
      cases e : eval d (B x x) with
      | false => rfl
      | true => exact False.elim (h ⟨x,e⟩)
    have kill (s : V) (_ : s∈a::tail) (x : V) : p (add x (B s s))=p x := by
      simp only [p,el,killed];cases eval d x <;> rfl
    obtain ⟨t,one⟩:=active
    have bal : total (o::a::tail) (character ∘ p)=0 := by
      have flip (x : V) : character (p (add t x))=(-1)*character (p x) := by
        simp only [p,el,one];cases eval d x <;> decide
      have v:=inv t (character ∘ p)
      change total (o::a::tail) (fun x=>character (p (add t x)))=total (o::a::tail) (character ∘ p) at v
      rw [totalCong _ _ _ flip,linearLeft] at v
      change (-1)*total (o::a::tail) (character ∘ p)=_ at v
      omega
    have c:=diagonalQuotient add o zr zz A Q B al l r apn m 1 hm (by decide)
      (a::tail) pts nd size inv half choose p false [character] (by decide) kill
      (by intro chi mchi y; simp at mchi;subst chi;cases y <;> decide)
      (by intro y;cases y <;> decide)
      (by intro chi mchi;simp at mchi;subst chi;exact bal)
      (by intro chi mchi x y;simp at mchi;subst chi;change character (eval d x)*character (eval d y)=character (eval d (add x y));rw [el];exact signProduct _ _)
    exact even c.1
#print axioms allWidthDiagonalDetected
end RoundSixScalar
