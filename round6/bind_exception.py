from pathlib import Path
import re,sys
sys.dont_write_bytecode=True
p=Path(__file__).resolve().parent
from six_orbits import M,P,rays
import numpy as np
tag=23839;packed=9502720
J=[11,26,41,56,131,146,161,176]
line=next(s for s in (p/'rankone/z4-5/actions.txt').read_text().splitlines() if s.startswith('23839 '))
cs=list(map(int,line.split()[2:]));h=int.from_bytes(bytes(cs),'little')
v=np.bitwise_xor.reduce(M[np.array(cs,dtype=np.uint8)[:,None],P[J]],axis=0);mask=sum((int(v[r])==0)<<i for i,r in enumerate(rays))
assert mask.bit_count()==5
s=f'''import ScalarCorpus
import SepticException
namespace SepticBinding
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rootsAndImage : (Septic.roots {h} {mask} && ScalarCorpus.isScalar {h} &&
 ((List.range 17).filter (fun i=>CubicKernel.bit {mask} i==1)).length==5)=true := by decide +kernel
theorem cubicCoefficients : ((Septic.exps.zip (ScalarCorpus.hc {h}) ++ (BoundaryKernel.termsOf 127 {packed}).drop 8).filter (fun t=>t.2!=0))=SepticBranch.termList := by decide +kernel
#print axioms rootsAndImage
#print axioms cubicCoefficients
end SepticBinding
'''
(p/'SepticBinding.lean').write_text(s.replace('t.2!=0','t.2 != 0'))
print('packed coefficient',packed,'root mask',mask,'J word',h)
