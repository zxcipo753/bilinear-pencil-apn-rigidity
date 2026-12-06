import PencilThree
namespace PencilAxisThree
open PencilThree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def pencils := [108721476,63110980,125753156,47372100,53401412,100605764,63119172,
  109083972,109076292,99207492,53332292,131880775]
def rightKernel (p a : Nat) :=
  (all8.find? (fun k=> k != 0 && bmap p k a == 0)).getD 0
def tr (p a : Nat) := bmap p a (rightKernel p a)
def inner (x y : Nat) :=
  let w := x &&& y
  (atBit w 0 + atBit w 1 + atBit w 2)%2
def ann (p : Nat) := (all8.filter fun mask=>all8.all fun a=>a==0 || inner mask (tr p a)==0).length
def step (p a b bad : Nat) :=
  if a==0 || b==0 || a==b then bad else
    all8.foldl (fun acc y =>
      if y<(y^^^a) && y<(y^^^b) && y<(y^^^a^^^b) then
        acc ||| matchesDD 0 y a b ||| matchesDD (tr p a) y a b
      else acc) bad
def remaining (p : Nat) := ones ^^^ all8.foldl (fun v a => all8.foldl (fun w b=>step p a b w) v) 0
def countBits (s : Nat) := ((List.range 4096).filter fun i => atBit s i == 1).length
theorem axisCounts : ((pencils.map fun p => (ann p, countBits (remaining p))) ==
 [(1,4),(1,4),(1,4),(2,0),(1,4),(1,4),(2,0),(1,4),(1,4),(2,0),(2,0),(1,4)]) = true := by decide +kernel
#print axioms axisCounts
end PencilAxisThree
