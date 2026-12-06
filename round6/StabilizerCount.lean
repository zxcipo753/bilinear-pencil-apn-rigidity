import LabelCover
namespace StabilizerCount
open NormalCover PencilFour LabelCover
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def normals (w : List Nat) := pk (range.map fun a=>(range.find? (fun l=>
 l != 0 && w.all (fun m=>parity (l&&&lin m a)==0))).getD 0) 4
def prefixOK (ns g n : Nat) := (List.range (n-1)).all (fun a0=> (List.range (n-1)).all (fun b0=>
 let a:=a0+1;let b:=b0+1
 parity (nib ns a&&&b)==parity (nib ns (lin g a)&&&lin g b)))
def preserves (k r g : Nat) := (List.range r).all (fun i=> (spanBasis k r).any (fun m=>conjugates g (rowAt k i) m))
def candidates (ns k r g i : Nat) : Nat→List Nat
 | 0=>if preserves k r g then [g] else []
 | s+1=>(List.range 15).flatMap (fun z=>
   let v:=z+1;let n:=1<<<i;let f:=g ||| (v<<<(4*i))
   if (List.range n).any (fun u=>lin g u==v) || !prefixOK ns f (2*n) then [] else candidates ns k r f (i+1) s)
def stabilizer (k r : Nat) := candidates (normals (spanBasis k r)) k r 0 0 4
def allLabels (r : Nat) :=
 let top:=(List.range 4).foldl (fun m i=>(List.range (4-r)).foldl (fun s j=>s&&&(bits^^^variableMask (4*i+r+j))) m) bits
 (List.range ((1<<<r)-1)).foldl (fun m ell0=>
    let ell:=ell0+1
    let dead:=(List.range 4).foldl (fun s i=>
       let v:=(List.range r).foldl (fun a j=>if (ell>>>j)%2==1 then a^^^variableMask (4*i+j) else a) 0
       s&&&(bits^^^v)) bits
    m&&&(bits^^^dead)) top
def pop (bitsToCount : Nat) := (List.range 16).foldl (fun s j=>
 let lower:=bits^^^variableMask j
 (s&&&lower)+((s>>>(1<<<j))&&&lower)) bitsToCount
def coeffAction (k r g : Nat) := pk ((List.range r).map (fun i=>
 ((List.range (1<<<r)).find? (fun c=>conjugates g (rowAt k i) (matrix k c))).getD 16)) 4
def fixed (k r g : Nat) := let ac:=coeffAction k r g
 (List.range 4).foldl (fun cur i=>(List.range r).foldl (fun m j=>
   let rhs:=(List.range r).foldl (fun s h=>if (nib ac h>>>j)%2==1 then s^^^variableMask (4*i+h) else s) 0
   m&&&(bits^^^(rhs^^^component (nib g i) j))) cur) (allLabels r)
def certificate (k r : Nat) (gs : List Nat) (ordinary useful n nr : Nat) :=
 let good:=if r==4 then validMask k else 0
 (let got:=stabilizer k r; got.length==gs.length && gs.all got.contains && (gs.tail.zip gs).all (fun (y,x)=>x<y)) && pop (allLabels r)==ordinary && pop good==useful &&
 (gs.map (fun g=>pop (fixed k r g))).sum==gs.length*n &&
 (gs.map (fun g=>pop ((fixed k r g)&&&good))).sum==gs.length*nr
end StabilizerCount
