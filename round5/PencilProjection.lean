import LinearShift
import BilinearAxis

namespace PencilProjection
open LinearShift

/-- For a fixed input difference, the two axis rows partition the output.
Projection along the difference of the rows therefore makes the derivative and
the whole output have precisely the same multiset of projected values. -/
theorem projectedDerivative {V W : Type} (points image : List V) (der translate : V → V)
    (project : V → W) (same : ∀ y, project (translate y) = project y)
    (twice : ((points.map der).Perm (image ++ image)))
    (partition : points.Perm (image ++ image.map translate)) :
    (points.map (project ∘ der)).Perm (points.map project) := by
  have a := twice.map project
  have b := partition.map project
  simp only [List.map_append,List.map_map] at a b
  have eq : (project ∘ translate) = project := funext same
  rw [eq] at b
  exact a.trans b.symm

private theorem zeroOn {V : Type} (xs : List V) (f : V → Int)
    (h : ∀ x, x∈xs → f x=0) : total xs f=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + total xs f = 0
    rw [h x (.head _), ih (fun t ht => h t (.tail _ ht))]; rfl

/-- The zero-frequency Walsh square follows by summing all autocorrelations. -/
theorem walshSquare {V : Type} (add : V → V → V) (zero : V) (tail : List V) (f : V → Int)
    (inv : translationSums add (zero::tail)) (q : Int)
    (atZero : ac add (zero::tail) f zero=q)
    (away : ∀ a, a∈tail → ac add (zero::tail) f a=0) :
    total (zero::tail) f * total (zero::tail) f = q := by
  rw [← totalAC add _ inv]
  change ac add (zero::tail) f zero + total tail (ac add (zero::tail) f) = q
  rw [atZero,zeroOn tail _ away,Int.add_zero]

private theorem evenSquare (n : Nat) (h : n*n%2=0) : n%2=0 := by
  rw [Nat.mul_mod] at h
  have b := Nat.mod_lt n (by decide : 0<2)
  by_cases e : n%2=0
  · exact e
  · have z : n%2=1 := by omega
    simp [z] at h

theorem oddPowerHasNoSquare (t x : Nat) : x*x ≠ 2^(2*t+1) := by
  induction t generalizing x with
  | zero =>
    intro h
    change x*x=2 at h
    by_cases e : 2≤x
    · have k:=Nat.mul_self_le_mul_self e; omega
    · have u : x=0 ∨ x=1 := by omega
      rcases u with rfl|rfl <;> contradiction
  | succ t ih =>
    intro h
    let v := 2^(2*t+1)
    have exp : 2*(t+1)+1=(2*t+1)+2 := by omega
    rw [exp,Nat.pow_add] at h
    change x*x = v*4 at h
    have even := evenSquare x (by rw [h];omega)
    have hx : x = 2*(x/2) := by omega
    have k : 4*((x/2)*(x/2))=v*4 := by
      calc
        _ = (2*(x/2))*(2*(x/2)) := by
          change (2*2)*((x/2)*(x/2))=(2*(x/2))*(2*(x/2))
          ac_rfl
        _ = x*x := by rw [←hx]
        _ = _ := h
    exact ih (x/2) (by change (x/2)*(x/2)=v;omega)

private theorem signedRoot (t : Nat) (w : Int) (h : w*w=(2:Int)^(2*t)) :
    w=(2:Int)^t ∨ w= -((2:Int)^t) := by
  have e : (2:Int)^(2*t)=(2:Int)^t*(2:Int)^t := by rw [show 2*t=t+t by omega, Int.pow_add]
  rw [e] at h
  have he := congrArg Int.natAbs h
  simp only [Int.natAbs_mul] at he
  exact Int.natAbs_eq_natAbs_iff.mp (Nat.mul_self_inj.mp he)

private theorem sumOfSignedRoots (ws : List Int) (p : Int) (h : ∀ w,w∈ws → w=p ∨ w= -p) :
    ∃ s : Int, ws.sum=p*s ∧ s%2=(ws.length:Int)%2 := by
  induction ws with
  | nil => exact ⟨0,by simp,by decide⟩
  | cons w ws ih =>
    obtain ⟨s,hs,h2⟩:=ih (fun v hv => h v (.tail _ hv))
    obtain e|e:=h w (.head _)
    · refine ⟨1+s,?_,?_⟩
      · simp only [List.sum_cons,hs,e,Int.mul_add,Int.mul_one]
      · simp only [List.length_cons,Int.natCast_succ];omega
    · refine ⟨s-1,?_,?_⟩
      · simp only [List.sum_cons,hs,e,Int.mul_sub,Int.mul_one];omega
      · simp only [List.length_cons,Int.natCast_succ];omega

/-- Nyberg's numerical bound from the nontrivial zero-frequency Walsh squares
and the Fourier inversion identity at the zero output. -/
theorem quotientDimension (t r : Nat) (ht : 0<t) (hr : 0<r) (ws : List Int)
    (len : ws.length+1=2^r)
    (squares : ∀ w,w∈ws → w*w=(2:Int)^(2*t))
    (fib : Int) (inverse : (2:Int)^r*fib = (2:Int)^(2*t)+ws.sum) : r≤t := by
  apply Classical.byContradiction
  intro wider
  have h : t+1≤r := by omega
  let p : Int := 2^t
  obtain ⟨s,hs,hmod⟩ := sumOfSignedRoots ws p (fun w hw => signedRoot t w (squares w hw))
  have hp : p>0 := Int.pow_pos (by decide)
  have rp : (2:Int)^r=p*(2*((2:Int)^(r-(t+1)))) := by
    dsimp only [p]
    rw [← Int.pow_succ',← Int.pow_add]
    congr 1
    omega
  have tp : (2:Int)^(2*t)=p*(2*((2:Int)^(t-1))) := by
    dsimp only [p]
    rw [← Int.pow_succ',← Int.pow_add]
    congr 1
    omega
  rw [hs,rp,tp,← Int.mul_add,Int.mul_assoc] at inverse
  have nonzero : p ≠ 0 := by omega
  have cancelled := Int.eq_of_mul_eq_mul_left nonzero inverse
  let b : Int := 2^(r-(t+1))
  let c : Int := 2^(t-1)
  have e : 2*(b*fib)=2*c+s := by
    change (2*b)*fib=2*c+s at cancelled
    rwa [Int.mul_assoc] at cancelled
  have even : (2^r:Nat)%2=0 := by
    cases r with
    | zero => omega
    | succ r => rw [Nat.pow_succ];omega
  have n : (ws.length:Int)%2=1 := by omega
  omega

theorem oddWidthNoCharacter (t : Nat) (w : Int) (eq : w*w=(2:Int)^(2*t+1)) : False := by
  have h:=congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow] at h
  exact oddPowerHasNoSquare t w.natAbs h

#print axioms projectedDerivative
#print axioms walshSquare
#print axioms oddWidthNoCharacter
#print axioms quotientDimension
end PencilProjection
