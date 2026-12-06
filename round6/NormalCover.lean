import PencilFour
namespace NormalCover
open PencilFour
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def parity (v : Nat) :=
 let v:=v ^^^ (v>>>8);let v:=v ^^^ (v>>>4);let v:=v ^^^ (v>>>2)
 (v ^^^ (v>>>1))%2
def eqRow (a l : Nat) :=
 (if a%2==1 then l else 0) + (if (a>>>1)%2==1 then l<<<4 else 0) +
 (if (a>>>2)%2==1 then l<<<8 else 0) + (if (a>>>3)%2==1 then l<<<12 else 0)
def rowAt (bs j : Nat) := (bs>>>(16*j))%65536
def insertRow (bs v : Nat) : Nat→Nat
 | 0=>bs
 | n+1=>if v==0 then bs else
   let j:=v.log2;let w:=rowAt bs j
   if w==0 then bs ||| (v<<<(16*j)) else insertRow bs (v^^^w) n
def solution (bs f : Nat) := range.foldl (fun v j=>
 let row:=rowAt bs j
 if row != 0 && parity (row&&&v)==1 then v^^^(1<<<j) else v) (1<<<f)
def bitCount (v : Nat) : Nat→Nat
 | 0=>0
 | n+1=>if v==0 then 0 else (bitCount (v&&&(v-1)) n)+1
def spanList (vs : List Nat) := vs.foldl (fun (s : List Nat) v=>s++s.map (fun x=>x^^^v)) [0]
def subMask (n u v : Nat) := (List.range n).foldl (fun w j=>
 if parity (j&&&u)==0 && parity (j&&&v)==0 then w ||| (1<<<j) else w) 0
def masks (d : Nat) : List (Nat×Nat) := Id.run do
 let n:=1<<<d
 let mut out:=[]
 for u in [:n] do
  for v in [:n] do
   let r:=d-(if u==0 then 0 else 1)-(if v==0 then 0 else 1)
   if (u==0 || (u<v && v<(u^^^v))) && (r==3 || r==4) then out:=(r,subMask n u v)::out
 return out
def masks3 := masks 3
def masks4 := masks 4
def masks5 := masks 5
def countSpaces (bs : Nat) := Id.run do
 let free:=range.filter fun f=>rowAt bs f==0
 let d:=free.length
 if d<3 then return 0
 if d>5 then return 2^48
 let e:=spanList (free.map (solution bs))
 let n:=1<<<d
 let mut kernels:=[]
 for a in [1:16] do
  let mask:=e.zipIdx.foldl (fun k (m,i)=>if lin m a==0 then k ||| (1<<<i) else k) 0
  if bitCount mask 32 != n/8 then return 0
  kernels:=mask::kernels
 let subs:=if d==3 then masks3 else if d==4 then masks4 else masks5
 return subs.foldl (fun total (r,w)=>
   if kernels.all (fun k=>bitCount (k&&&w) 32 == (1<<<r)/8) then total+(if r==3 then 1 else 65536) else total) 0
def tails (a used bs : Nat) : Nat→Nat
 | 0=>countSpaces bs
 | n+1=>range.foldl (fun t l=>if ((used>>>l)%2)==0 && parity (a&&&l)==1
       then t+tails (a+1) (used ||| (1<<<l)) (insertRow bs (eqRow a l) 16) n else t) 0
def prefixData (p : Nat) := (List.range 7).foldl (fun (v : Nat×Nat) i=>
 let l:=nib p i;(v.1 ||| (1<<<l), insertRow v.2 (eqRow (i+1) l) 16)) (0,0)
def validPrefix (p : Nat) := (List.range 7).all (fun i=>parity ((i+1)&&&nib p i)==1) &&
 bitCount (prefixData p).1 8==7
def prefixCount (p : Nat) := let d:=prefixData p;tails 8 d.1 d.2 8
def invMat (m : Nat) := (List.range 15).all (fun i=>lin m (i+1) !=0)
def spanBasis (k r : Nat) := spanList ((List.range r).map (rowAt k))
def normalPrefix (w : List Nat) := pk ((List.range 7).map fun i=>
 (range.find? (fun l=>l != 0 && w.all (fun m=>parity (l&&&lin m (i+1))==0))).getD 0) 4
def conjugates (g m n : Nat) := [1,2,4,8].all fun a=>lin g (lin m a)==lin n (lin g a)
def spaceWitness (p r candidate representative g : Nat) :=
 let w:=spanBasis candidate r
 let rep:=spanBasis representative r
 (r==3 || r==4) && (w.filter (·==0)).length==1 &&
 (List.range 15).all (fun i=> (w.filter (fun m=>lin m (i+1)==0)).length==w.length/8 &&
   w.all (fun m=>lin m (i+1) != i+1)) && normalPrefix w==p &&
 invMat g && (List.range r).all (fun j=>w.any (fun n=>conjugates g (rowAt representative j) n))
#print axioms prefixCount
#print axioms spaceWitness
end NormalCover
