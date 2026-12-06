from kernel_replay import M,P,X,descriptors,normals,root
import numpy as np
from itertools import combinations
sub=root/'marked_six'
wits=[l.split() for l in (sub/'exception_witness.txt').read_text().splitlines()]
jexp=[11,26,41,56,131,146,161,176,21,81]
cc=[124,139,211,102,54,99,219,205,240,82]
lut=np.bitwise_xor.reduce(np.array([M[c,P[e]] for e,c in zip(jexp,cc)]),axis=0)
packed=hex(int.from_bytes(lut.tobytes(),'little'))
base='''import DirectionProof
open CubicKernel DirectionProof
namespace MixedSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
base+=f'def cube := {packed}\n'
base+='''def lookupNat : List Nat → Nat → Nat
 | [],_ => 0 | v::_,0 => v | _::xs,n+1 => lookupNat xs n
def lit (v i j k : Nat) := bit v i * bit v j * bit v k
def moment (sel i j k : Nat) := (xs.foldl (fun s x=>
 let t:=sel-1
 let val:=if sel==0 then pick cube x else
   xorB (pick cube x) (mult (2^(t%8)) (pick (lookupNat quadTables (t/8)) x))
 s+lit val i j k) 0)%2
def form (i j k : Nat) :=
 let c:=moment 0 i j k
 c + (List.range 40).foldl (fun s r=>s + (((moment (r+1) i j k+c)%2) <<< (r+1))) 0
'''
from audit_cubic import lo
trip=list(combinations(range(8),3))
forms={}
for typ,*v in wits:
 if typ!='M':continue
 id,j=map(int,v)
 if id in forms:continue
 a,b,c=trip[id];mask=2**a+2**b+2**c
 mom=lambda arr:int(np.count_nonzero((arr&mask)==mask)%2)
 ct=mom(lut);g=ct+sum((ct^mom(lut^row))<<(1+t) for t,row in enumerate(lo));forms[id]=g
 base+=f'theorem moment{id} : form {a} {b} {c} = {g} := by decide +kernel\n#print axioms moment{id}\n'
ws=[];extra=[]
for typ,*v in wits:
 if typ=='M':
    i,j=map(int,v);extra.append((forms[i]<<32)+(1<<(j+73)));continue
 w=int(v[0]);a,b=divmod(w,256);f,g=descriptors(lut,w)
 dd=lut^lut[X^a]^lut[X^b]^lut[X^a^b];n,m=normals[tuple(sorted(set((dd^dd[0]).tolist())))]
 ws.append(a+(b<<8)+(n<<16)+(m<<24)+(f<<32)+(g<<73))
base+='def directions : List Nat := ['+','.join(map(hex,ws))+']\n'
base+='def momentMultiples : List Nat := ['+','.join(map(hex,extra))+']\n'
terms=','.join(f'({e},{c})' for e,c in zip(jexp,cc))
base+=f'theorem polynomial : (xs.all fun x=>pick cube x == ([{terms}] : List (Nat×Nat)).foldl (fun v t=>xorB v (mult t.2 (powF x t.1))) 0)=true := by decide +kernel\n'
base+='def allowedMoments : List Nat := '+str(list(forms.values()))+'\n'
base+='''theorem admissibleMultipliers : (momentMultiples.all fun w=>
 allowedMoments.contains ((w >>> 32)%2^41) && (List.range 41).any (fun i=> w >>> 73 == 1<<<i))=true := by decide +kernel
#print axioms admissibleMultipliers
theorem planeData : (directions.all (dataOK cube))=true := by decide +kernel
theorem unitIdentity : gramOK (directions++momentMultiples)=true := by decide +kernel
theorem uniformOutputs : ((List.range 8).all fun i=>(List.range 8).all fun j=>(List.range 8).all fun k=>
  i≥j || j≥k || xs.foldl (fun s x=>s+lit x i j k) 0==32)=true := by decide +kernel
/-- A square-free monomial on eight bits with a missing variable has even sum. -/
theorem lowDegreeSums : ((List.range 255).all fun m=>
  (xs.foldl (fun s x=>s+(if (List.range 8).all (fun k=>bit m k==0 || bit x k==1) then 1 else 0)) 0)%2==0)=true := by decide +kernel
theorem degreeBudget (a b c : Nat) (h : (a≤1 ∧ b≤3 ∧ c≤3) ∨ (a≤2 ∧ b≤2 ∧ c≤3)) : a+b+c≤7 := by
  cases h with
  | inl h => exact Nat.add_le_add (Nat.add_le_add h.1 h.2.1) h.2.2
  | inr h => exact Nat.add_le_add (Nat.add_le_add h.1 h.2.1) h.2.2
#print axioms polynomial
#print axioms planeData
#print axioms unitIdentity
#print axioms uniformOutputs
#print axioms lowDegreeSums
#print axioms degreeBudget
end MixedSix
'''
(root/'MarkedException.lean').write_text(base)
