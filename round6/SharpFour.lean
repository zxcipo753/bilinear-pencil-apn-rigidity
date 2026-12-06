import PencilFour
namespace SharpFour
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def tensor := 5171523927101331720
def offset := 13933548117773275136
def table := 0x228b8524fb56f9ec5fe49bed9a2176cf2ce6f4f8b0a5c11273ee41f609d9db1e3e941bc0e128e2a63baf6cd13d2ed45df069bacccacb6ac8c7c5c65a5eb6e9dc4818a87e7fcd4f931cc250a20fac23ebd66559b2148e27bd70d8ea993cb46e8a4447260af5f3a429887937deb83391391aaa0716fea07c973403fd757b4b4c08bbbc0e89837a966b36f18438e72a3aa735a11fd578c9ce154a0bae6364621746f7c3d00d19c4ad5132fa1354300558b5b94e1181826745bf9e60499f432de50431dfd3a3d771907495776f8792573f532fd242ef0c7298daa99d25fcb1fff2026de01db7dd8f5bbe618c68ab55e84d01b37d5c2b669ce3808d06524086201000
def val (x : Nat) := (table>>>(8*x))%256
def row (x y : Nat) := y ^^^ PencilFour.tensor tensor x y ^^^ PencilFour.nib offset x
theorem openTable : ((List.range 16).all fun x=>(List.range 16).all fun y=>
 val (16*row x y+x)==16*row y x+y)=true := by decide +kernel
theorem bijective : ((List.range 256).foldl (fun s x=>s ||| (1<<<val x)) 0)=2^256-1 := by decide +kernel
def counts (h : Nat) := (List.range 256).foldl (fun (state : Nat×Nat×Bool) x=>
 let y:=x^^^h
 if x≥y then state else
 let unit:=1<<<(val x^^^val y)
 (state.1|||unit,state.2.1|||(state.1&&&unit),state.2.2 || (state.2.1&&&unit)  != 0)) (0,0,false)
theorem atMostFour : ((List.range 255).all (fun x=>!(counts (x+1)).2.2))=true := by decide +kernel
theorem attained : ((8 : Nat)^^^153==224^^^113 && 8 != 153 && 8 != 224 && 8 != 113 &&
 val 8^^^val 153==36 && val 224^^^val 113==36)=true := by decide +kernel
#print axioms openTable
#print axioms bijective
#print axioms atMostFour
#print axioms attained
end SharpFour
