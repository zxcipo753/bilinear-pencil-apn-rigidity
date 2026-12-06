"""Bind one attaining eight-bit table to its row polynomial and exact differential bound."""
from pathlib import Path
p=Path(__file__).resolve().parent
actual=[list(map(int,l.split())) for l in (p/'pencil/opened_witnesses.tsv').read_text().splitlines()[1:]]
ix,q,a,b,c,d,dy,delta=next(v for v in actual if v[-1]==4)
t=next(int(r[1]) for l in (p/'pencil/exceptions.txt').read_text().splitlines() if (r:=l.split()) and int(r[0])==ix and int(r[2])==q)
def R(x,y):
    v=y^(q>>(4*x)&15)
    for u in range(4):
        for w in range(4):
            if (x>>u)&(y>>w)&1:v^=t>>(16*u+4*w)&15
    return v
S=[0]*256
for x in range(16):
    for y in range(16):S[16*R(x,y)+x]=16*R(y,x)+y
assert len(set(S))==256
src=f'''import PencilFour
namespace SharpFour
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def tensor := {t}
def offset := {q}
def table := {hex(int.from_bytes(bytes(S),'little'))}
def val (x : Nat) := (table>>>(8*x))%256
def row (x y : Nat) := y ^^^ PencilFour.tensor tensor x y ^^^ PencilFour.nib offset x
theorem openTable : ((List.range 16).all fun x=>(List.range 16).all fun y=>
 val (16*row x y+x)==16*row y x+y)=true := by decide +kernel
theorem bijective : ((List.range 256).foldl (fun s x=>s ||| (1<<<val x)) 0)=2^256-1 := by decide +kernel
def counts (h : Nat) := (List.range 256).foldl (fun (state : Nat×Nat×Bool) x=>
 let y:=x^^^h
 if x≥y then state else
 let unit:=1<<<(val x^^^val y)
 (state.1|||unit,state.2.1|||(state.1&&&unit),state.2.2 || (state.2.1&&&unit)!=0)) (0,0,false)
theorem atMostFour : ((List.range 255).all (fun x=>!(counts (x+1)).2.2))=true := by decide +kernel
theorem attained : (({a} : Nat)^^^{b}=={c}^^^{d} && {a}!= {b} && {a}!= {c} && {a}!= {d} &&
 val {a}^^^val {b}=={dy} && val {c}^^^val {d}=={dy})=true := by decide +kernel
#print axioms openTable
#print axioms bijective
#print axioms atMostFour
#print axioms attained
end SharpFour
'''
(p/'SharpFour.lean').write_text(src.replace(')!=0',') != 0').replace('!= ',' != '))
print('A identity; tensor',hex(t),'offset',hex(q),'representative',ix,'input pairs',a,b,c,d,'output difference',dy)
