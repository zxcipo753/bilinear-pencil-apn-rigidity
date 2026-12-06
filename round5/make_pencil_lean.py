"""Certify each normalized offset fibre over all 4096 offsets in one 4096-bit vector."""
from pathlib import Path
root=Path(__file__).resolve().parent
def tt(j,b):
    return sum(1<<h for h in range(4096) if (h>>(3*j+b))&1)
header='''import Init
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
'''
lines=[]
for s in (root/'pencil_witnesses.txt').read_text().splitlines():
    p,*w=map(int,s.split())
    lines.append(f'theorem offsets{p} : covers {p} {w} = true := by decide +kernel\n#print axioms offsets{p}\n')
(root/'PencilThree.lean').write_text(header+''.join(lines)+'end PencilThree\n')
