"""Find short, similarity-invariant fingerprints for the 76 matrix spaces."""
from pathlib import Path
from functools import lru_cache
from collections import Counter
p=Path(__file__).resolve().parent;data=p/'pencil'
source=(p/'space_invariants.py').read_text()
exec(compile(source[:source.index('groups={}')],'invariant setup','exec'))
features={}
for k,r,W in spaces:
    sums=[0]*127
    for x in W:
        for y in W:
            atoms=[x,y,mul(x,y),mul(y,x),mul(x,x),mul(y,y),mul(mul(x,y),x)]
            lut=[0]
            for v in atoms:lut+=[u^v for u in lut]
            for i,m in enumerate(lut[1:]):sums[i]+=1<<(9*rank(m))
    features[k]=sums
chosen=[];keys={k:(r,) for k,r,W in spaces}
while len(set(keys.values()))!=76:
    i=max((i for i in range(127) if i not in chosen),key=lambda f:len(set(keys[k]+(v[f],) for k,v in features.items())))
    new={k:keys[k]+(v[i],) for k,v in features.items()}
    if len(set(new.values()))<=len(set(keys.values())):break
    keys=new;chosen.append(i)
print('discriminating masks',*[i+1 for i in chosen],'distinguished spaces',len(set(keys.values())))
assert len(set(keys.values()))==76
(data/'signature_keys.tsv').write_text('\n'.join(' '.join(map(str,(k,*row))) for k,row in sorted(keys.items()))+'\n')
s='''import NormalCover
namespace PencilSignatures
open NormalCover PencilFour
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def multiplyMatrix (a b : Nat) := pk ([0,1,2,3].map fun j=>lin a (nib b j)) 4
def rankMatrix (a : Nat) := 4-((range.filter fun x=>lin a x==0).length.log2)
'''
for i in chosen:
    terms=['x','y','multiplyMatrix x y','multiplyMatrix y x','multiplyMatrix x x','multiplyMatrix y y','multiplyMatrix (multiplyMatrix x y) x']
    expr=' ^^^ '.join(t for j,t in enumerate(terms) if (i+1)>>j&1)
    s+=f'def code{i} (x y : Nat) := 1<<<(9*rankMatrix ({expr}))\n'
s+='def hist (w : List Nat) (f : Nat→Nat→Nat) := w.foldl (fun s x=>s+w.foldl (fun t y=>t+f x y) 0) 0\nend PencilSignatures\n'
(p/'SpaceSignatures.lean').write_text(s)
out=data/'signature_lean';out.mkdir(exist_ok=True)
for i,(k,values) in enumerate(sorted(keys.items())):
    s='import SpaceSignatures\nnamespace PencilSignatures.Checked\nopen NormalCover\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
    r,*flags=values
    s+=f'theorem fingerprint{i} : (let w:=spanBasis {k} {r}; ['+','.join(f'hist w code{j}' for j in chosen)+']=='+str(flags)+')=true := by decide +kernel\n'
    (out/f'Ref{i}.lean').write_text(s+f'#print axioms fingerprint{i}\nend PencilSignatures.Checked\n')
s='import SpaceSignatures\nnamespace PencilSignatures.Checked\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
# The dimension and each finite histogram fit in 48 bits. Pack just to compare finite signatures.
assert all(max(key)<2**48 for key in keys.values())
nums=sorted(sum(c<<(48*i) for i,c in enumerate(key)) for key in keys.values())
s+='def independentCodes : List Nat := '+str(nums)+'\ntheorem distinct : (independentCodes.length==76 && (independentCodes.tail.zip independentCodes).all (fun (b,a)=>a<b))=true := by decide +kernel\n#print axioms distinct\nend PencilSignatures.Checked\n'
(out/'Distinct.lean').write_text(s)
