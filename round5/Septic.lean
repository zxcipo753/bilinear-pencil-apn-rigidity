import CubicKernel
open CubicKernel
namespace Septic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def change := 0x3a1d9a4dd3e402015e2f9a4d080402019fc22010d3e4020180402010080402016c1d914de8e45e01722f914d63045e0102c29710e8e45e016a40971063045e01
def inverse := 0xe1e1e1e1e1e1e1e1d5d5d5d5d9d9d9d9a914a914a914a91479f479f44928492892927f7f92927f7fffff8f8f3f3ffefe7e5be7937e5be793d1d90aa1fcb6d53d
def kTable := 0xedece1e0bdbcb1b05d5c51500d0c0100
def exps := [11, 26, 41, 56, 131, 146, 161, 176]
def rr:=List.range 8
def mulEntry (s t i j : Nat) := rr.foldl (fun acc r=>xorB acc (mult (pick s (8*i+r)) (pick t (8*r+j)))) 0
theorem basisInvertible : (rr.all fun i=>rr.all fun j=>
 mulEntry change inverse i j==(if i==j then 1 else 0) && mulEntry inverse change i j==(if i==j then 1 else 0))=true := by decide +kernel
def power (x e : Nat) := if e==0 then 1 else powF x e
def evaluate (i u v : Nat) := rr.foldl (fun acc k=>xorB acc (mult (pick change (8*i+k)) (mult (power u (7-k)) (power v k)))) 0
theorem binarySeptic : (rr.all fun i=>(List.range 16).all fun a=>(List.range 16).all fun b=>
 let u:=pick kTable a
 let v:=pick kTable b
 let z:=powF (xorB u (mult 2 v)) (exps[i]!)
 evaluate i u v==mult z z) = true := by decide +kernel
def ray (j : Nat) := if j==16 then 1 else xorB (pick kTable j) 2
def cubic (c x : Nat) := rr.foldl (fun z i=>xorB z (mult (pick c i) (powF x (exps[i]!)))) 0
def roots (c r : Nat) := (List.range 17).all fun j=>(cubic c (ray j)==0)==(bit r j==1)
def six (s c : Nat) := xs.all fun uv=>
 let u:=pick kTable (uv%16)
 let v:=pick kTable (uv/16)
 let x:=xorB u (mult 2 v)
 let z:=cubic c x
 mult z z==(List.range 17).foldl (fun t j=>
   if bit s j==0 then t else mult t (if j==16 then v else xorB u (mult (pick kTable j) v))) x
theorem seven127 : (roots 0x9c1947618da6a42d 127 && xs.all (fun x=>let z:=cubic 0x9c1947618da6a42d x; powF z 16==z)) = true := by decide +kernel
#print axioms seven127
theorem seven319 : (roots 0x813272de6e9f826d 319 && xs.all (fun x=>let z:=cubic 0x813272de6e9f826d x; powF z 16==z)) = true := by decide +kernel
#print axioms seven319
theorem seven367 : (roots 0xd64d27feff2a1086 367 && xs.all (fun x=>let z:=cubic 0xd64d27feff2a1086 x; powF z 16==z)) = true := by decide +kernel
#print axioms seven367
theorem seven415 : (roots 0xcd78bd4aabbd297c 415 && xs.all (fun x=>let z:=cubic 0xcd78bd4aabbd297c x; powF z 16==z)) = true := by decide +kernel
#print axioms seven415
theorem seven871 : (roots 0x2509fe70c1ffe974 871 && xs.all (fun x=>let z:=cubic 0x2509fe70c1ffe974 x; powF z 16==z)) = true := by decide +kernel
#print axioms seven871
theorem six63 : (roots 0x31b959dd00f4b049 63 && six 63 0x31b959dd00f4b049)=true := by decide +kernel
#print axioms six63
theorem six95 : (roots 0xe505052006feddf 95 && six 95 0xe505052006feddf)=true := by decide +kernel
#print axioms six95
theorem six123 : (roots 0x1a7ccdfb00e7ed5b 123 && six 123 0x1a7ccdfb00e7ed5b)=true := by decide +kernel
#print axioms six123
theorem six399 : (roots 0xcda3a27c00cd007c 399 && six 399 0xcda3a27c00cd007c)=true := by decide +kernel
#print axioms six399
#print axioms basisInvertible
#print axioms binarySeptic
end Septic
