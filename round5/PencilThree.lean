import Init
namespace PencilThree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def atBit (x j : Nat) := (x >>> j)%2
def mat (u x : Nat) := (if atBit x 0==1 then u%8 else 0) ^^^
    (if atBit x 1==1 then (u >>> 3)%8 else 0) ^^^ (if atBit x 2==1 then (u >>> 6)%8 else 0)
def bmap (p x y : Nat) := (if atBit x 0==1 then mat (p%512) y else 0) ^^^
   (if atBit x 1==1 then mat ((p >>> 9)%512) y else 0) ^^^ (if atBit x 2==1 then mat (p >>> 18) y else 0)
def all8 := List.range 8
def pencilOK (p : Nat) := all8.all fun x => all8.all fun a =>
   a==0 || ((bmap p x a) != a)
def noMutual (p : Nat) := all8.all fun a => all8.all fun b =>
   a==0 || b==0 || bmap p a b != 0 || bmap p b a != 0
def rightCorankOne (p : Nat) := all8.all fun a => a==0 ||
   ((all8.filter fun b => b != 0 && bmap p b a==0).length==1)
theorem contraryPencil : (pencilOK 108721476 && noMutual 108721476 && rightCorankOne 108721476) = true := by decide +kernel
#print axioms contraryPencil
def ones := 2^4096-1
def varMask (j k : Nat) := 2^(2^(3*j+k)) * (2^(2^(3*j+k))-1) * (ones / (2^(2^(3*j+k+1))-1))
def offsetMask (y k : Nat) := match y with
 | 3 => varMask 0 k | 5 => varMask 1 k | 6 => varMask 2 k | 7 => varMask 3 k | _ => 0
def matchesDD (rhs y a c : Nat) := ([0,1,2] : List Nat).foldl (fun mask k =>
   let t := offsetMask y k ^^^ offsetMask (y^^^a) k ^^^ offsetMask (y^^^c) k ^^^ offsetMask (y^^^a^^^c) k
   mask &&& (if atBit rhs k==1 then t else ones^^^t)) ones
def hits (p z : Nat) :=
 let h:=z%64
 let k:=(z >>> 6)%64
 let x:=(z >>> 12)%8
 let y:=(z >>> 15)%8
 let a:=h/8
 let b:=h%8
 let c:=k/8
 let d:=k%8
 if h==0 || k==0 || h==k then 0 else
   (matchesDD (bmap p a d ^^^ bmap p c b) x a c) &&&
      (matchesDD (bmap p b c ^^^ bmap p d a) y b d)
def covers (p : Nat) (witnesses : List Nat) := witnesses.foldl (fun t z => t ||| hits p z) 0 == ones
theorem offsetIndexing : ((List.range 4).all fun j => ([0,1,2] : List Nat).all fun k =>
   (List.range 4096).all fun h => atBit (varMask j k) h == atBit h (3*j+k)) = true := by decide +kernel
#print axioms offsetIndexing
theorem offsets47372100 : covers 47372100 [127105, 129665, 127554, 130627, 111817, 111755, 258177, 260737, 258626, 261699, 259273, 259211, 192769, 258433, 195329, 260993, 194116, 259142, 260167, 186637] = true := by decide +kernel
#print axioms offsets47372100
theorem offsets53332292 : covers 53332292 [127105, 128641, 258177, 259713, 192769, 258433, 194305, 259969, 258305, 192897, 259841, 194433, 195652, 194629, 261702, 260679, 186444, 186637, 260172, 260365, 261198, 261519, 225538, 258370, 226050, 258882, 258307, 225603, 259331, 226627] = true := by decide +kernel
#print axioms offsets53332292
theorem offsets53401412 : covers 53401412 [127105, 130177, 127554, 130627, 111817, 111690, 111755, 258177, 261249, 258626, 261699, 259273, 259146, 259211, 192769, 258433, 195841, 261505, 194116, 194629, 260679, 186444] = true := by decide +kernel
#print axioms offsets53401412
theorem offsets63110980 : covers 63110980 [127105, 129153, 127554, 111817, 258177, 260225, 258626, 259273, 192769, 258433, 194817, 260481, 194116, 261577, 261198, 260678, 261191, 186697, 252106, 260353, 194945, 259652, 225538, 258370, 226050, 258882, 226948, 259780, 227974, 219530] = true := by decide +kernel
#print axioms offsets63110980
theorem offsets63119172 : covers 63119172 [127105, 129153, 127554, 130115, 111817, 111755, 258177, 260225, 258626, 261187, 259273, 259211, 192769, 258433, 194817, 260481, 194117, 260678, 259143, 186444] = true := by decide +kernel
#print axioms offsets63119172
theorem offsets99207492 : covers 99207492 [127105, 128641, 258177, 259713, 192769, 258433, 194305, 259969, 258305, 192897, 259841, 194433, 195140, 261702, 186697, 261577, 186444, 186637, 260172, 260365, 261198, 261519, 225538, 258370, 226050, 258882, 258307, 225603, 259331, 226627] = true := by decide +kernel
#print axioms offsets99207492
theorem offsets100605764 : covers 100605764 [127105, 130177, 127554, 129091, 111755, 258177, 261249, 258626, 260163, 259211, 192769, 258433, 195841, 261505, 259143, 186697, 195140, 261577, 186444, 186637, 195661, 258305, 260425, 225538, 258370, 226050, 258882, 258307, 225603, 259717, 243023] = true := by decide +kernel
#print axioms offsets100605764
theorem offsets108721476 : covers 108721476 [127105, 130689, 127554, 130115, 111817, 111690, 111755, 258177, 261761, 258626, 261187, 259273, 259146, 259211, 192769, 258433, 196353, 262017, 194629, 186697, 186444, 195853] = true := by decide +kernel
#print axioms offsets108721476
theorem offsets109076292 : covers 109076292 [127105, 129153, 127554, 129603, 111817, 111690, 111755, 258177, 260225, 258626, 260675, 259273, 259146, 259211, 192769, 258433, 194817, 260481, 196165, 259654, 261191, 261198] = true := by decide +kernel
#print axioms offsets109076292
theorem offsets109083972 : covers 109083972 [127105, 129153, 127554, 129603, 111817, 111690, 111755, 258177, 260225, 258626, 260675, 259273, 259146, 259211, 192769, 258433, 194817, 260481, 195653, 261577, 186444, 195660] = true := by decide +kernel
#print axioms offsets109083972
theorem offsets125753156 : covers 125753156 [127105, 130689, 127554, 129603, 111755, 258177, 261761, 258626, 260675, 259211, 192769, 258433, 196353, 262017, 259142, 186697, 194629, 261577, 186444, 195916, 186637, 258305, 260425, 225538, 258370, 226050, 258882, 258307, 225603, 226948, 210190] = true := by decide +kernel
#print axioms offsets125753156
theorem offsets131880775 : covers 131880775 [127105, 129665, 127554, 130627, 111755, 258177, 260737, 258626, 261699, 259211, 192769, 258433, 195329, 260993, 193604, 261577, 261191, 186697, 195661, 261198, 261519, 192897, 187849, 225538, 258370, 226050, 258882, 258307, 225603, 259268, 210316] = true := by decide +kernel
#print axioms offsets131880775
end PencilThree
