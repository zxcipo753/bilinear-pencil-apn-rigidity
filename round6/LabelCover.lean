import NormalCover
import PostCatalogue
namespace LabelCover
open PencilFour NormalCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def unit (i : Nat) := 1<<<i
def bits := unit 65536-1
def variableMask (j : Nat) :=
 let k:=unit j
 let base:=unit k
 base*(base-1)*(bits/(base*base-1))
def component (a j : Nat) := (if a%2==0 then 0 else variableMask j) ^^^
 (if (a>>>1)%2==0 then 0 else variableMask (4+j)) ^^^
 (if (a>>>2)%2==0 then 0 else variableMask (8+j)) ^^^
 (if (a>>>3)%2==0 then 0 else variableMask (12+j))
def factorMask (a b : Nat) := (List.range 4).foldl (fun m j=>
 let v:=component a j
 m &&& (if (b>>>j)%2==1 then v else bits^^^v)) bits
def glMask := (List.range 15).foldl (fun cur i=>cur &&& (bits^^^factorMask (i+1) 0)) bits
def matrix (k c : Nat) := (if c%2==0 then 0 else rowAt k 0) ^^^ (if (c>>>1)%2==0 then 0 else rowAt k 1) ^^^
 (if (c>>>2)%2==0 then 0 else rowAt k 2) ^^^ (if (c>>>3)%2==0 then 0 else rowAt k 3)
def radicals (k : Nat) := pk (range.map (fun a=>
  ((List.range 15).find? (fun i=>lin (matrix k (i+1)) a==0)).getD 15+1)) 5
def rad (rs a : Nat) := (rs>>>(5*a))%32
def validMask (k : Nat) := let rs:=radicals k
 (List.range 15).foldl (fun cur a0=>(List.range (15-a0)).foldl (fun m b0=>
   let a:=a0+1;let b:=b0+a
   m &&& (bits^^^(factorMask a (rad rs b) &&& factorMask b (rad rs a)))) cur) glMask
def transform (k w : Nat) :=
 let t:=w%65536;let id:=(w>>>16)%16384;let i:=(w>>>30)%65536;let o:=w>>>46
 let p:=PostCatalogue.atIndex id
 id<10321 && invMat i && invMat o && (List.range 4).all (fun a=>
   let ma:=matrix k (nib t a);let arg:=nib i a
   (List.range 4).all (fun b=>nib ma b == lin o (tensor p arg (nib i b))))
def segment (k lo expected : Nat) (rs : List Nat) :=
 let m:=rs.foldl (fun acc w=>acc ||| (1<<<(w%65536-lo))) 0
 m==expected && rs.all (fun w=>lo≤w%65536 && w%65536<lo+4096 && transform k w)
end LabelCover
