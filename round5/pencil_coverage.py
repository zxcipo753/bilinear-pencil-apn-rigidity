"""Emit finite parameter coverage proofs for the three-bit pencil using bitsets of third matrices."""
from pathlib import Path
from collections import defaultdict
root=Path(__file__).resolve().parent
def apply(m,x):return (m&7 if x&1 else 0)^((m>>3)&7 if x&2 else 0)^((m>>6)&7 if x&4 else 0)
def pack(v):return sum(t<<(3*i) for i,t in enumerate(v))
gl=[g for g in range(512) if len({apply(g,i) for i in range(8)})==8]
good=[i for i in range(512) if (i^273) in gl];gmask=sum(1<<i for i in good)
cases=defaultdict(list)
refs=[int(l.split()[0]) for l in (root/'pencil_fibres.txt').read_text().splitlines()[1:]]
for p in refs:
 for t in gl:
    ti=[next(x for x in range(8) if apply(t,x)==y) for y in range(8)]
    def B(x,y):return apply((p&511 if x&1 else 0)^((p>>9)&511 if x&2 else 0)^((p>>18)&511 if x&4 else 0),y)
    z=sum(ti[B(apply(t,1<<i),apply(t,1<<j))]<<(9*i+3*j) for i in range(3) for j in range(3))
    cases[z&511].append((z>>9&511,z>>18,t,p))
h='''import PencilThree
namespace PencilCover
open PencilThree
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
h+=f'def good : List Nat := {good}\ndef refs : List Nat := {refs}\n'
h+='def shifts : Nat → Nat\n'
for a in range(512): h+=f' | {a} => {hex(sum(1<<(k^a) for k in good))}\n'
h+=' | _ => 0\n'
h+='def zeros : Nat → Nat → Nat\n'
for b in range(1,8):
 for rhs in range(8):
    h+=f' | {b},{rhs} => {hex(sum(1<<k for k in range(512) if apply(k,b)==rhs))}\n'
h+=' | _,_ => 0\n'
h+='''def mask := 2^512-1
def nz := [1,2,3,4,5,6,7]
def rowgood (m : Nat) := nz.all fun b=> mat m b != b
theorem allowedFirst : ((List.range 512).all fun i=> good.contains i == rowgood i) = true := by decide +kernel
def kern (ij : List Nat) (a b : Nat) :=
 let c:=mat (ij[a%4]!) b
 if a<4 then (if c==0 then mask else 0) else zeros b c
def rowKeep (i j : Nat) : Nat := Id.run do
 if !rowgood (i^^^j) then return 0
 let ij:=[0,i,j,i^^^j]
 let mut w:=shifts 0 &&& shifts i &&& shifts j &&& shifts (i^^^j)
 for a in nz do
   let mut seen:=0
   for b in nz do
     let right:=kern ij b a
     w:=w &&& (mask ^^^ (right &&& (seen ||| kern ij a b)))
     seen:=seen ||| right
 return w
def validTransport (i data : Nat) :=
 let j:=data%512
 let k:=(data>>>9)%512
 let t:=(data>>>18)%512
 let ref:=data>>>27
 let p:=i+512*j+262144*k
 refs.contains ref && nz.all (fun x=>mat t x != 0) &&
   ([1,2,4] : List Nat).all (fun x=>([1,2,4] : List Nat).all fun y =>
     mat t (bmap p x y)==bmap ref (mat t x) (mat t y))
def checkRow (i : Nat) (dest : List Nat) :=
 dest.all (validTransport i) && good.all (fun j =>
    rowKeep i j == dest.foldl (fun acc d=> if d%512==j then acc ||| (1<<<((d>>>9)%512)) else acc) 0)
'''
h+='theorem zeroTables : (nz.all fun b=>(List.range 8).all fun t=>(List.range 512).all fun k=> (((zeros b t)>>>k)%2==1)==(mat k b==t))=true := by decide +kernel\n'
# Split field lookup tests for the full shift table so memory cost is limited.
for start in range(0,512,16):
 h+=f'theorem shift{start} : ((List.range 16).all fun r=>(List.range 512).all fun k=> (((shifts ({start}+r))>>>k)%2==1)==(atBit (shifts 0) (k^^^({start}+r))==1))=true := by decide +kernel\n'
h+='theorem shiftZero : ((List.range 512).all fun i=> (atBit (shifts 0) i==1)==rowgood i)=true := by decide +kernel\n#print axioms allowedFirst\n#print axioms zeroTables\n#print axioms shiftZero\nend PencilCover\n'
(root/'PencilCover.lean').write_text(h)
for start in range(0,len(good),24):
 s='import PencilCover\nnamespace PencilCover\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
 for i in good[start:start+24]:
    dat=[j+(k<<9)+(t<<18)+(r<<27) for j,k,t,r in cases[i]]
    s+=f'theorem coverage{i} : checkRow {i} {dat} = true := by decide +kernel\n#print axioms coverage{i}\n'
 s+='end PencilCover\n';(root/f'PencilRow{start}.lean').write_text(s)
