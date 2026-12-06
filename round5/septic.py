"""Build the binary-septic change of basis, its inverse, and exact ray-table certificates."""
from actions import *
rays2=[int(v) for v in rays]
def pack(v):return hex(int.from_bytes(bytes(v),'little'))
matrix=[]
for j in J:
    cols=[1]+[0]*7
    for b in range(8):
        if not (j>>b)&1:continue
        w=(2**(b+1))%15
        f=int(P[(2**(b+1))%255,theta])
        cols=[v^(int(M[f,cols[t-w]]) if t>=w else 0) for t,v in enumerate(cols)]
    matrix.append(cols)
A=np.column_stack([np.array(matrix,dtype=np.uint8),np.eye(8,dtype=np.uint8)])
for j in range(8):
    p=next(i for i in range(j,8) if A[i,j]);A[[p,j]]=A[[j,p]]
    A[j]=M[P[254,A[j,j]],A[j]]
    for i in range(8):
        if i!=j:A[i]^=M[A[i,j],A[j]]
inv=A[:,8:].flatten()
src='''import CubicKernel
open CubicKernel
namespace Septic
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''
src+=f'def change := {pack(sum(matrix,[]))}\ndef inverse := {pack(inv)}\ndef kTable := {pack(K)}\ndef exps := {J}\n'
src+='''def rr:=List.range 8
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
'''
for sh in shapes:
 c,H=form(sh);src+=f'theorem seven{sh} : (roots {pack(c)} {sh} && xs.all (fun x=>let z:=cubic {pack(c)} x; powF z 16==z)) = true := by decide +kernel\n#print axioms seven{sh}\n'
for l in (ROOT/'six_cores.txt').read_text().splitlines():
 sh,n,m,*co=map(int,l.split());src+=f'theorem six{sh} : (roots {pack(co)} {sh} && six {sh} {pack(co)})=true := by decide +kernel\n#print axioms six{sh}\n'
src+='#print axioms basisInvertible\n#print axioms binarySeptic\nend Septic\n';(ROOT/'Septic.lean').write_text(src)
