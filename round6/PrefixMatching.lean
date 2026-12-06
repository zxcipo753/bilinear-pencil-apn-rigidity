import NormalCover
namespace PrefixMatching
open NormalCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def cell (v i : Nat) := (v>>>(24*i))%2^24
def extend (tab l : Nat) := (List.range 128).foldl (fun packed mask=>
  let n:=(List.range 7).foldl (fun count j=>
    if (mask>>>j)%2==1 && parity ((j+1)&&&l)==1 then count+cell tab (mask^^^(1<<<j))
    else count) (cell tab mask)
  packed ||| (n<<<(24*mask))) 0
/-- Process each dual point once. Cell M counts assignments with image labels exactly M
on the input side. Skipping the dual point or matching it to one new input are disjoint. -/
def dynamic (first : Nat) :=
 let init:=if first==0 then 1 else (1<<<24)
 let final:=(List.range 15).foldl (fun v i=>if i+1==first then v else extend v (i+1)) init
 cell final 127
theorem complete : dynamic 0=413568 := by decide +kernel
#print axioms complete
end PrefixMatching
