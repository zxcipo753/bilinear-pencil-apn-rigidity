from pathlib import Path
from itertools import permutations
p=Path(__file__).resolve().parent;d=p/'pencil';out=d/'prefix_lean';out.mkdir(exist_ok=True)
def lin(m,x):
    v=0
    for j in range(4):
        if x>>j&1:v^=(m>>(4*j))&15
    return v
H=[]
for m in range(65536):
    if m&0x888:continue
    tab=[lin(m,x) for x in range(16)]
    if len(set(tab))!=16:continue
    inv=[tab.index(1<<i) for i in range(4)]
    du=sum((sum(((w&v).bit_count()&1)<<i for i,v in enumerate(inv)))<<(4*j) for j,w in enumerate([1,2,4,8]))
    H.append(m|(du<<16))
assert len(H)==1344
def chunks():
    s='import NormalCover\nnamespace PrefixOrbits\nopen PencilFour NormalCover\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    for i in range(0,len(H),32):
        s+=f'def h{i//32} : List Nat := '+str(H[i:i+32])+'\n'
    s+='def hgroup := '+ ' ++ '.join(f'h{i}' for i in range(42))+'\n'
    s+='''
def masks (m : Nat) := pk ([1,2,4,8].map (lin m)) 4
def goodGroup (z : Nat) := let m:=z%65536;let d:=z>>>16
 invMat m && (m&&&0x888)==0 &&
 [1,2,4,8].all (fun i=>[1,2,4,8].all (fun j=>parity ((lin m i)&&&(lin d j))==parity (i&&&j)))
def increasing : List Nat → Bool
 | [] => true
 | a::as => (as.zip (a::as)).all (fun (b,c)=>c<b)
theorem certifiedGroup : (hgroup.length==1344 && hgroup.all goodGroup && increasing (hgroup.map (·%65536)))=true := by decide +kernel
def reversePrefix (p : Nat) := (List.range 7).foldl (fun t i=>(t<<<4) + nib p i) 0
def moved (v p : Nat) := (List.range 7).foldl (fun t i=>
 let a:=lin (v%65536) (i+1)
 t ||| ((lin (v>>>16) (nib p i))<<<(4*(a-1)))) 0
def certifiedPrefix (p weight : Nat) := let key:=reversePrefix p
 let data:=hgroup.foldl (fun (s : Bool×Nat) g=>
   let to:=moved g p
   (s.1 && key≤reversePrefix to,s.2+(if p==to then 1 else 0))) (true,0)
 data.1 && data.2*weight==1344
def prefixTotal (a used : Nat) : Nat→Nat
 | 0=>1
 | k+1=>range.foldl (fun s l=>if (used>>>l)%2==0 && parity (a&&&l)==1 then s+prefixTotal (a+1) (used ||| (1<<<l)) k else s) 0
#print axioms certifiedGroup
end PrefixOrbits
'''
    return s
(p/'PrefixOrbits.lean').write_text(chunks())
rows=[list(map(int,l.split())) for l in (d/'prefixes.txt').read_text().splitlines()]
assert len(set(x for x,w in rows))==322 and sum(w for x,w in rows)==413568
for k in range(0,len(rows),6):
    head='import PrefixOrbits\nnamespace RoundSixPrefixOrbits\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    for i,(x,w) in enumerate(rows[k:k+6],k):
        head+=f'theorem orbit{i} : PrefixOrbits.certifiedPrefix {x} {w}=true := by decide +kernel\n#print axioms orbit{i}\n'
    (out/f'Orbit{k}.lean').write_text(head+'end RoundSixPrefixOrbits\n')
