from pathlib import Path
from kernel_replay import planes
from actions import form,shapes,K,ROOT
pack=lambda z:int.from_bytes(bytes(z),'little')
code=sum(v<<(16*j) for j,v in enumerate(planes))
pref='''import DirectionProof
namespace BoundaryKernel
open CubicKernel DirectionProof
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
pref+=f'def codeTable := {hex(code)}\ndef fieldK := {hex(pack(K))}\n'
pref+='def hCoeffs : Nat → List Nat\n'
for sh in shapes:pref+=f' | {sh} => '+str(list(map(int,form(sh)[0])))+'\n'
pref+=''' | _ => []
def embed (c : Nat) := xorB (pick fieldK (c%16)) (mult 2 (pick fieldK (c/16)))
def termsOf (sh z : Nat) : List (Nat × Nat) :=
 let p:=embed (pick z 0)
 let q:=embed (pick z 1)
 let r:=embed (pick z 2)
 let t:=embed (pick z 3)
 let top := ([11,26,41,56,131,146,161,176] : List Nat).zip (hCoeffs sh)
 top ++ [(21,xorB p (mult 2 r)),(81,xorB (powF p 16) (mult 2 (powF r 16))),
         (76,xorB q (mult 2 t)),(196,xorB (powF q 16) (mult 2 (powF t 16)))]
def codeAt (idx : Nat) := (codeTable >>> (16*idx))%65536
def bindRows : List (Nat × Nat) → Nat → Option Nat
 | [],_ => some 0
 | (i,w)::ws,lo =>
   if lo≤i && i<2159 && codeAt i==256*pick w 0+pick w 1 then
     (bindRows ws (i+1)).map (fun v=>v+(1<<<i))
   else none
def certificate (sh z bitmap lut : Nat) (ws : List (Nat × Nat)) :=
 (hCoeffs sh).length==8 && bindRows ws 0 == some bitmap &&
   verify lut (termsOf sh z) (ws.map Prod.snd)
#print axioms certificate
end BoundaryKernel
'''
(ROOT/'BoundaryKernel.lean').write_text(pref)
