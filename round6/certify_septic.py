"""Produce kernel-checkable conditional identities and independently audit the degree-two evaluations."""
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here.parent/'round5'),str(here.parent/'round4')]
from kernel_replay import M,P,emb,probes,X,normals,descriptors,J
from audit_cubic import lo,image
from itertools import combinations
import numpy as np
sub=here/'rankone/z4-5';out=here/'rankone/exception_lean';out.mkdir(exist_ok=True)
co=list(map(int,next(l for l in (sub/'actions.txt').read_text().splitlines() if l.startswith('23839 ')).split()[2:]))
r=int(emb[0x91]);terms=list(zip(J,co))+[(21,int(M[2,r])),(81,int(M[2,P[16][r]]))]
lut=np.bitwise_xor.reduce(np.array([M[c,P[e]] for e,c in terms]),axis=0)
proofs=json.loads((sub/'branch_proofs.json').read_text())
pairs=set()
for signs,proof in proofs:
    assert len(signs)==6 and [x[0] for x in signs]==list(range(6));pairs.add(sum(b<<i for i,b in signs))
assert pairs==set(range(64))
trip=list(combinations(range(8),3));items={tuple(t) for _,proof in proofs for t in proof}
period=[0]+[1<<i for i in range(40)]+[(1<<i)|(1<<j) for i,j in combinations(range(40),2)]
def pack(values):return int.from_bytes(np.packbits(values,bitorder='little').tobytes(),'little')
one=(1<<821)-1
basis=[one]+[sum(((n>>j)&1)<<k for k,n in enumerate(period)) for j in range(40)]
# Build all evaluations directly from completed truth tables. The second verifier does not use Gaussian elimination.
done={}; moments={}; planes={}; forms={};z=lut^probes
def moment(arr,mask):return np.count_nonzero((arr&mask)==mask,axis=-1)%2
for it in sorted(items):
    typ,*idx=it
    if typ=='W':
        w=idx[0];a,b=divmod(w,256)
        actual=image(lut,a,b);assert len(actual)==64
        da=probes[:,0]^probes[:,a]^probes[:,b]^probes[:,a^b];done[it]=pack(np.isin(da,actual))
        u,v=descriptors(lut,w)
        dd=lut^lut[X^a]^lut[X^b]^lut[X^a^b];n,m=normals[tuple(sorted(set((dd^dd[0]).tolist())))]
        planes[w]=a+(b<<8)+(n<<16)+(m<<24)+(u<<32)+(v<<73)
    elif typ=='M':
        i,j=idx
        if i not in forms:
            mask=sum(1<<k for k in trip[i]);cf=int(moment(lut,mask))
            forms[i]=cf+sum((cf^int(moment(lut^row,mask)))<<(1+g) for g,row in enumerate(lo))
            moments[i]=pack(moment(z,mask))
        done[it]=moments[i]&basis[j]
    else:
        i,b,j=idx;done[it]=(basis[i+1]^(one*b))&basis[j]
head='import DirectionProof\nopen CubicKernel DirectionProof\nnamespace SepticBranch\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
template=(here.parent/'round5/MarkedException.lean').read_text()
text=head+'def cube := '+hex(int.from_bytes(lut.tobytes(),'little'))+'\n'+template[template.index('def lookupNat'):template.index('theorem moment0')]
text+='def termList : List (Nat×Nat) := ['+','.join(f'({a},{b})' for a,b in terms)+']\n'
text+='theorem polynomial : (xs.all fun x=>pick cube x == termList.foldl (fun v t=>xorB v (mult t.2 (powF x t.1))) 0)=true := by decide +kernel\n#print axioms polynomial\n'
for i,v in sorted(forms.items()):
    a,b,c=trip[i];text+=f'theorem moment{i} : form {a} {b} {c}={v} := by decide +kernel\n#print axioms moment{i}\n'
text+='def allowedMoments : List Nat := '+str(sorted(forms.values()))+'\n'
text+='''def allowedRow (key w : Nat) :=
 let l:=(w>>>32)%2^41;let r:=w>>>73
 ((allowedMoments.contains l || (List.range 6).any (fun j=>l == (1<<<(j+1))+(key>>>j)%2)) &&
 (List.range 41).any (fun j=>r==1<<<j))
def valid (key : Nat) (ds extra : List Nat) := key<64 && ds.all (dataOK cube) && extra.all (allowedRow key) && gramOK (ds++extra)
theorem sixBitCover (z : Nat) : z%64<64 ∧ ∀ j : Fin 6, ((z%64)>>>j.val)%2=(z>>>j.val)%2 := by
 constructor
 · exact Nat.mod_lt _ (by decide)
 · intro j
   have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 := by omega
   rcases cases with h|h|h|h|h|h <;> simp [h,Nat.shiftRight_eq_div_pow] <;> omega
#print axioms sixBitCover
end SepticBranch
'''
(here/'SepticException.lean').write_text(text)
for signs,proof in proofs:
    key=sum(b<<i for i,b in signs);direct=0;ds=[];extra=[]
    for t in proof:
        direct^=done[tuple(t)]
        if t[0]=='W':ds.append(planes[t[1]]);continue
        if t[0]=='M':_,i,j=t;form=forms[i]
        else:
            _,i,b,j=t;assert key>>i&1==b;form=(1<<(i+1))+b
        extra.append((form<<32)+(1<<(73+j)))
    assert direct==one and len(proof)<1024
    d='import SepticException\nnamespace SepticBranchProofs\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    d+=f'def ds{key} : List Nat := ['+','.join(map(hex,ds))+']\n'
    d+=f'def extra{key} : List Nat := ['+','.join(map(hex,extra))+']\n'
    d+=f'theorem branch{key} : SepticBranch.valid {key} ds{key} extra{key}=true := by decide +kernel\n#print axioms branch{key}\nend SepticBranchProofs\n'
    (out/f'Branch{key}.lean').write_text(d)
print('branches',len(proofs),'total product terms',sum(len(p) for s,p in proofs),'unique planes',len(planes),'independent affine moment forms',len(forms),'actual completed-table probes',len(period))
