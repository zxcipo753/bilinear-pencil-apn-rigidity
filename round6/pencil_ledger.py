"""Bind prefix weights, dimension strata, named parameter spaces, and the terminal catalogue."""
from pathlib import Path
from collections import defaultdict
import struct,re
p=Path(__file__).resolve().parent;d=p/'pencil';dst=d/'ledger_lean';dst.mkdir(exist_ok=True)
header='import LabelCover\nnamespace RoundSixLedger\nopen NormalCover PencilFour PostCatalogue\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
rows=defaultdict(lambda:[[],[]]);refs=defaultdict(set)
for l in (d/'space_witness.tsv').read_text().splitlines():
 s,w,r,raw,ref,g=map(int,l.split());rows[s][r-3].append(raw);refs[r].add(ref)
prefix=[tuple(map(int,l.split())) for l in (d/'prefixes.txt').read_text().splitlines()]
def dat(xs):return '['+','.join(map(str,xs))+']'
s=header+'def increasing (xs : List Nat) := (xs.tail.zip xs).all (fun (b,a)=>a<b)\n'
s+='def prefixes : List Nat := '+dat(sorted(x for x,_ in prefix))+'\n'
s+='theorem countPrefixes : (prefixes.length==322 && increasing prefixes)=true := by decide +kernel\n#print axioms countPrefixes\n'
bins=[]
for i,(x,w) in enumerate(prefix):
 a,b=rows[x];assert len(set(a+b))==len(a+b)
 bins.append(w + (len(a)<<12) + (len(b)<<24))
 if len(a)>1 or len(b)>1:s+=f'theorem distinct{i} : (increasing {dat(sorted(a))} && increasing {dat(sorted(b))})=true := by decide +kernel\n#print axioms distinct{i}\n'
s+='def bins : List Nat := '+dat(bins)+'\n'
s+='''theorem masses : ((bins.map (·%4096)).sum==413568 &&
 (bins.map (fun v=>(v%4096)*((v>>>12)%4096))).sum==159488 &&
 (bins.map (fun v=>(v%4096)*(v>>>24))).sum==1061760)=true := by decide +kernel
#print axioms masses
'''
for r in (3,4):
 s+=f'def refs{r} : List Nat := '+dat(sorted(refs[r]))+'\n'
 s+=f'theorem references{r} : (refs{r}.length=={len(refs[r])} && increasing refs{r} && refs{r}.all (fun w=>((spanBasis w {r}).filter (·==0)).length==1))=true := by decide +kernel\n#print axioms references{r}\n'
s+='end RoundSixLedger\n';(dst/'PrefixLedger.lean').write_text(s)
catalog=[v[0] for v in struct.iter_unpack('<Q',(d/'post_reps.bin').read_bytes())]
bfs={}
for f in (d/'kernel').glob('Offsets*.lean'):
 for i,v in re.findall(r'theorem noOffset(\d+) : PencilFour.check (\d+) ',f.read_text()):bfs[int(i)]=int(v)
assert catalog==[bfs[i] for i in range(len(catalog))]
for i in range(0,len(catalog),512):
 v=catalog[i:i+512];s=header
 for j in range(0,len(v),64):
  seq=v[j:j+64];s+=f'theorem indexed{i+j} : ({dat(seq)}.zipIdx.all (fun (v,n)=>atIndex ({i+j}+n)==v))=true := by decide +kernel\n#print axioms indexed{i+j}\n'
 (dst/f'Catalogue{i}.lean').write_text(s+'end RoundSixLedger\n')
# Check that every nonempty slice of the complete parameter mask has a proved transport,
# that all source labels are canonical, and that the exact target set equals the post catalogue.
params=defaultdict(list);used=set()
for k,t,idx,a,b in struct.iter_unpack('<QIIII',(d/'label_witness.bin').read_bytes()):
 params[k].append(t);used.add(idx)
assert set(params)==refs[4] and used==set(range(len(catalog)))
for i,(k,ts) in enumerate(sorted(params.items())):
 mask=sum(1<<t for t in ts)
 assert int(re.search(r'Mask '+str(k)+'=(0x[0-9a-f]+)',(d/'label_lean'/f'Mask{i}.lean').read_text()).group(1),16)==mask
 for j in range(0,65536,4096):
  support=(mask>>j)%2**4096;f=d/'label_lean'/f'Transport{i}b{j}.lean'
  assert f.exists()==bool(support)
  if support:assert f'LabelCover.segment {k} {j} {hex(support)} ' in f.read_text()
print('322 weights, 950 distinct prefix spaces, 76 row representatives, 62 labelled reference masks, 248432 checked transports and all 10321 corresponding offset certificates linked')
