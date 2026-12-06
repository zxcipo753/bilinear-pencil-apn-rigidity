import NormalCover
namespace PencilSignatures
open NormalCover PencilFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def multiplyMatrix (a b : Nat) := pk ([0,1,2,3].map fun j=>lin a (nib b j)) 4
def rankMatrix (a : Nat) := 4-((range.filter fun x=>lin a x==0).length.log2)
def code115 (x y : Nat) := 1<<<(9*rankMatrix (multiplyMatrix x y ^^^ multiplyMatrix x x ^^^ multiplyMatrix y y ^^^ multiplyMatrix (multiplyMatrix x y) x))
def hist (w : List Nat) (f : Nat→Nat→Nat) := w.foldl (fun s x=>s+w.foldl (fun t y=>t+f x y) 0) 0
end PencilSignatures
