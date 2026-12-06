import LinearShift
open LinearShift
namespace SquareOrthogonal
variable {V : Type} (l : List V)
def dot (f g : V→Int) := total l (fun x=>f x*g x)
theorem productTotal (f g : V→Int) : total l f * total l g =
    total l (fun x=>total l (fun y=>f x*g y)) := by
  calc
    _ = total l (fun x=>f x*total l g) := (linearRight _ _ _).symm
    _ = _ := totalCong _ _ _ (fun x=>(linearLeft _ _ _).symm)
theorem transposeFour (f : V→V→V→V→Int) :
    total l (fun s=> total l (fun t=>total l (fun v=>total l (fun w=> f s t v w)))) =
    total l (fun v=> total l (fun w=>total l (fun s=>total l (fun t=> f s t v w)))) := by
  calc
    _ = total l (fun s=> total l (fun v=>total l (fun t=>total l (fun w=> f s t v w)))) :=
      totalCong _ _ _ (fun s=>swapSum _ _ _)
    _ = total l (fun v=> total l (fun s=>total l (fun t=>total l (fun w=> f s t v w)))) :=
      swapSum _ _ _
    _ = total l (fun v=> total l (fun s=>total l (fun w=>total l (fun t=> f s t v w)))) :=
      totalCong _ _ _ (fun v=>totalCong _ _ _ (fun s=>swapSum _ _ _))
    _ = _ := totalCong _ _ _ (fun v=>swapSum _ _ _)
def squareGram (m : V→V→Int) := total l (fun s=>total l (fun t=>dot l (m s) (m t) * dot l (m s) (m t)))
theorem transposeGram (m : V→V→Int) :
    squareGram l m=squareGram l (fun v s=>m s v) := by
  let P:=fun s t v w=>m s v*m t v*(m s w*m t w)
  let Q:=fun s t v w=>m s v*m s w*(m t v*m t w)
  calc
    _ = total l (fun s=>total l (fun t=>total l (fun v=>total l (fun w=>P s t v w)))) :=
      totalCong _ _ _ (fun s=>totalCong _ _ _ (fun t=>productTotal _ _ _))
    _ = total l (fun v=>total l (fun w=>total l (fun s=>total l (fun t=> P s t v w)))) :=
      transposeFour _ _
    _ = total l (fun v=>total l (fun w=>total l (fun s=>total l (fun t=> Q s t v w)))) :=
      totalCong _ _ _ (fun _=>totalCong _ _ _ (fun _=>totalCong _ _ _ (fun _=>totalCong _ _ _ (fun _=>by unfold P Q;ac_rfl))))
    _ = _ := totalCong _ _ _ (fun v=>totalCong _ _ _ (fun w=>(productTotal _ _ _).symm))
theorem totalNonneg (f : V→Int) (h : ∀ x,0≤f x) : 0≤total l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih => exact Int.add_nonneg (h x) ih
theorem zeroOfSum (f : V→Int) (nn : ∀ x,0≤f x) (h : total l f=0) {x : V} (hx : x∈l) : f x=0 := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    change f y+total ys f=0 at h
    have n:=totalNonneg ys _ nn
    have fpos:=nn y
    cases List.mem_cons.mp hx with
    | inl e=>subst y;omega
    | inr e=>exact ih (by omega) e
/-- Orthogonal rows of an arbitrary square sign matrix force orthogonal columns.
    Only the common diagonal squared norms are used. -/
theorem columns [DecidableEq V] (all : ∀ x,x∈l) (M : V→V→Int)
  (diag : ∀ x,dot l (M x) (M x)=dot l (fun s=>M s x) (fun s=>M s x))
  (rows : ∀ x y,x≠y → dot l (M x) (M y)=0) (v w : V) (different : v≠w) :
    dot l (fun s=>M s v) (fun s=>M s w)=0 := by
  let r:=fun a b=>dot l (M a) (M b)
  let c:=fun a b=>dot l (fun s=>M s a) (fun s=>M s b)
  let excess:=fun a b=>c a b*c a b-r a b*r a b
  have nonneg (a b : V) : 0≤excess a b := by
    by_cases e:a=b
    · subst b;change 0≤c a a*c a a-r a a*r a a
      have h : r a a=c a a :=diag a
      rw [h,Int.sub_self];exact Int.le_refl _
    · have h : r a b=0:=rows a b e
      unfold excess;rw [h,Int.zero_mul,Int.sub_zero]
      by_cases hn : 0≤c a b
      · exact Int.mul_nonneg hn hn
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have sum (a b : V) : c a b*c a b=r a b*r a b+excess a b := by unfold excess;omega
  have twice : squareGram l (fun s t=>M t s) =
      squareGram l M + total l (fun a=>total l (excess a)) := by
    calc
      _ = total l (fun a=>total l (fun b=>r a b*r a b+excess a b)) :=
        totalCong _ _ _ (fun a=>totalCong _ _ _ (sum a))
      _ = total l (fun a=>total l (fun b=>r a b*r a b)+total l (excess a)) :=
        totalCong _ _ _ (fun a=>linearSum _ _ _)
      _ = _ := linearSum _ _ _
  have t:=transposeGram l M
  have v0 : total l (fun a=>total l (excess a))=0 := by omega
  have hrow:=zeroOfSum l _ (fun a=>totalNonneg l _ (nonneg a)) v0 (all v)
  have hh:=zeroOfSum l _ (nonneg v) hrow (all w)
  change c v w*c v w-r v w*r v w=0 at hh
  have hv : r v w=0 := rows v w different
  rw [hv,Int.zero_mul,Int.sub_zero] at hh
  exact (Int.mul_eq_zero.mp hh).elim id id
theorem sumPerm {a b : List Int} (p : a.Perm b) : a.sum=b.sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (Int.add x) ih
  | swap a b s => change b+(a+s.sum)=a+(b+s.sum);omega
  | trans _ _ ih ik => exact ih.trans ik
/-- A character of a row difference sums to zero if the differences give a permutation. -/
theorem orthFromDifferences (add : V→V→V) (H : V→V→V) (chi : V→Int)
    (balanced : total l chi=0) (character : ∀ x y,chi (add x y)=chi x*chi y)
    (perms : ∀ s t,s≠t → (l.map (fun v=>add (H s v) (H t v))).Perm l)
    (s t : V) (d : s≠t) : dot l (fun v=>chi (H s v)) (fun v=>chi (H t v))=0 := by
  calc
    _ = total l (fun v=>chi (add (H s v) (H t v))) :=
      totalCong _ _ _ (fun v=>(character _ _).symm)
    _ = ((l.map (fun v=>add (H s v) (H t v))).map chi).sum := by rw [List.map_map]; rfl
    _ = total l chi := sumPerm ((perms _ _ d).map chi)
    _ = 0 := balanced
#print axioms orthFromDifferences
#print axioms columns
end SquareOrthogonal
