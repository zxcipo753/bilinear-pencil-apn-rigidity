import PencilAxisThree
open PencilThree PencilAxisThree
namespace RoundSixThree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def qval (code x : Nat) := match x with
 | 3=>code%8 | 5=>(code>>>3)%8 | 6=>(code>>>6)%8 | 7=>(code>>>9)%8 | _=>0
def gv (p q x : Nat) := bmap p x x ^^^ qval q x
def crossHit (p q a x y : Nat) := a != 0 && gv p q x ^^^ gv p q (x^^^a) ^^^ gv p q y ^^^ gv p q (y^^^a) == bmap p a a
def apnDiag (p q : Nat) := all8.all (fun a=>a==0 || all8.all (fun u=>all8.all (fun v=>u==v || (u^^^v)==a || gv p q u ^^^ gv p q (u^^^a) != gv p q v ^^^ gv p q (v^^^a))))
theorem witness0 : (apnDiag 108721476 819 && crossHit 108721476 819 1 0 6)=true := by decide +kernel
#print axioms witness0
theorem witness1 : (apnDiag 108721476 1148 && crossHit 108721476 1148 1 0 4)=true := by decide +kernel
#print axioms witness1
theorem witness2 : (apnDiag 108721476 2772 && crossHit 108721476 2772 5 0 1)=true := by decide +kernel
#print axioms witness2
theorem witness3 : (apnDiag 108721476 3389 && crossHit 108721476 3389 1 0 4)=true := by decide +kernel
#print axioms witness3
theorem witness4 : (apnDiag 63110980 1337 && crossHit 63110980 1337 1 0 6)=true := by decide +kernel
#print axioms witness4
theorem witness5 : (apnDiag 63110980 1358 && crossHit 63110980 1358 1 0 4)=true := by decide +kernel
#print axioms witness5
theorem witness6 : (apnDiag 63110980 2716 && crossHit 63110980 2716 3 0 5)=true := by decide +kernel
#print axioms witness6
theorem witness7 : (apnDiag 63110980 3259 && crossHit 63110980 3259 1 0 2)=true := by decide +kernel
#print axioms witness7
theorem witness8 : (apnDiag 125753156 700 && crossHit 125753156 700 6 0 2)=true := by decide +kernel
#print axioms witness8
theorem witness9 : (apnDiag 125753156 882 && crossHit 125753156 882 1 0 4)=true := by decide +kernel
#print axioms witness9
theorem witness10 : (apnDiag 125753156 1661 && crossHit 125753156 1661 3 0 4)=true := by decide +kernel
#print axioms witness10
theorem witness11 : (apnDiag 125753156 2142 && crossHit 125753156 2142 1 0 6)=true := by decide +kernel
#print axioms witness11
theorem witness12 : (apnDiag 53401412 1871 && crossHit 53401412 1871 1 0 2)=true := by decide +kernel
#print axioms witness12
theorem witness13 : (apnDiag 53401412 3004 && crossHit 53401412 3004 2 0 5)=true := by decide +kernel
#print axioms witness13
theorem witness14 : (apnDiag 53401412 3046 && crossHit 53401412 3046 2 0 1)=true := by decide +kernel
#print axioms witness14
theorem witness15 : (apnDiag 53401412 3929 && crossHit 53401412 3929 3 0 1)=true := by decide +kernel
#print axioms witness15
theorem witness16 : (apnDiag 100605764 924 && crossHit 100605764 924 6 0 3)=true := by decide +kernel
#print axioms witness16
theorem witness17 : (apnDiag 100605764 1278 && crossHit 100605764 1278 1 0 6)=true := by decide +kernel
#print axioms witness17
theorem witness18 : (apnDiag 100605764 3353 && crossHit 100605764 3353 3 0 5)=true := by decide +kernel
#print axioms witness18
theorem witness19 : (apnDiag 100605764 3826 && crossHit 100605764 3826 1 0 4)=true := by decide +kernel
#print axioms witness19
theorem witness20 : (apnDiag 109083972 980 && crossHit 109083972 980 5 0 1)=true := by decide +kernel
#print axioms witness20
theorem witness21 : (apnDiag 109083972 1393 && crossHit 109083972 1393 1 0 6)=true := by decide +kernel
#print axioms witness21
theorem witness22 : (apnDiag 109083972 3019 && crossHit 109083972 3019 1 0 4)=true := by decide +kernel
#print axioms witness22
theorem witness23 : (apnDiag 109083972 3164 && crossHit 109083972 3164 1 0 6)=true := by decide +kernel
#print axioms witness23
theorem witness24 : (apnDiag 109076292 700 && crossHit 109076292 700 2 0 5)=true := by decide +kernel
#print axioms witness24
theorem witness25 : (apnDiag 109076292 1393 && crossHit 109076292 1393 3 0 1)=true := by decide +kernel
#print axioms witness25
theorem witness26 : (apnDiag 109076292 2387 && crossHit 109076292 2387 1 0 2)=true := by decide +kernel
#print axioms witness26
theorem witness27 : (apnDiag 109076292 3826 && crossHit 109076292 3826 2 0 1)=true := by decide +kernel
#print axioms witness27
theorem witness28 : (apnDiag 131880775 686 && crossHit 131880775 686 1 0 4)=true := by decide +kernel
#print axioms witness28
theorem witness29 : (apnDiag 131880775 1913 && crossHit 131880775 1913 1 0 6)=true := by decide +kernel
#print axioms witness29
theorem witness30 : (apnDiag 131880775 2655 && crossHit 131880775 2655 4 0 2)=true := by decide +kernel
#print axioms witness30
theorem witness31 : (apnDiag 131880775 3213 && crossHit 131880775 3213 3 0 5)=true := by decide +kernel
#print axioms witness31
end RoundSixThree
