"""Bind rank-one scalar-septic ordinary certificates to the actual polynomial, orbit and bitmap."""
from pathlib import Path
import struct,sys,json,hashlib
sys.dont_write_bytecode=True
from six_orbits import M,P,K,rays
import numpy as np
here=Path(__file__).resolve().parent;sub=here/'rankone/z4-5';out=sub/'lean';out.mkdir(exist_ok=True)
old=here.parent/'round5'
base='''import MarkedSix
open Lean
namespace ScalarCorpus
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def hc (h : Nat) := (List.range 8).map (CubicKernel.pick h)
def check (h z bitmap lut : Nat) (ws : List (Nat×Nat)) :=
 BoundaryKernel.bindRows ws 0 == some bitmap &&
 DirectionProof.verify lut ((Septic.exps.zip (hc h)) ++ (BoundaryKernel.termsOf 127 z).drop 8) (ws.map Prod.snd)
elab "scalar_certificate% " h:num ppSpace z:num ppSpace w:num : term => do
 let (lut,ws):=MarkedSix.expanded (hc h.getNat) z.getNat w.getNat
 return mkApp5 (mkConst QUOTE_ScalarCorpus.check) (toExpr h.getNat) (toExpr z.getNat) (toExpr w.getNat) (toExpr lut) (toExpr ws)
def isScalar (h : Nat) := CubicKernel.xs.all (fun x=>let y:=Septic.cubic h x; CubicKernel.powF y 16==y)
end ScalarCorpus
'''
(here/'ScalarCorpus.lean').write_text(base.replace('QUOTE_',chr(96)))
jobs=[];info=[];rootTh=[];J=[11,26,41,56,131,146,161,176]
for line in (sub/'actions.txt').read_text().splitlines()[1:]:
    tag,zero,*coeff=map(int,line.split());h=int.from_bytes(bytes(coeff),'little')
    H=np.bitwise_xor.reduce(M[np.array(coeff,dtype=np.uint8)[:,None],P[J]],axis=0);mask=sum((int(H[r])==0)<<i for i,r in enumerate(rays))
    rootTh.append(f'theorem root{tag} : (ScalarCorpus.isScalar {h} && Septic.roots {h} {mask})=true := by decide +kernel\n#print axioms root{tag}')
    assert mask.bit_count() in (4,5)
    raw=(sub/f'orbits-{tag}.bin').read_bytes();n=len(raw)//4
    data=(sub/'certificates'/f'{tag}-0-{n}.bits').read_bytes()
    bits=0;win=0;pos=0
    f=out/f'R{tag}.lean'
    with f.open('w') as g:
        g.write('import ScalarCorpus\nnamespace ScalarOrdinary\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n')
        for j in range(n):
            z=struct.unpack_from('<I',raw,4*j)[0]
            size=struct.unpack_from('<H',data,pos)[0];v=int.from_bytes(data[pos+2:pos+size+2],'little');pos+=2+size
            if not size:
                assert (tag,j,z)==(23839,2,9502720)
                continue
            assert v!=0;win+=1;bits+=v.bit_count()
            g.write(f'theorem s{tag}r{j} : (scalar_certificate% {h} {z} {hex(v)})=true := by decide +kernel\n')
        g.write('end ScalarOrdinary\n')
    assert pos==len(data)
    jobs.append((tag,coeff)); info.append([tag,n,win,bits,hashlib.sha256(data).hexdigest(),hashlib.sha256(f.read_bytes()).hexdigest()])
(out/'manifest.json').write_text(json.dumps(info,indent=1)+'\n')
rootdir=here/'rankone/roots_lean';rootdir.mkdir(exist_ok=True)
for i in range(0,len(rootTh),12):
    (rootdir/f'Scalar{i}.lean').write_text('import ScalarCorpus\nnamespace ScalarRoots\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+'\n'.join(rootTh[i:i+12])+'\nend ScalarRoots\n')
rr=(here/'SixRunner.lean').read_text()
a=rr.index(' for (s,h) in');b=rr.index('   let reps',a)
rr=rr[:a]+''' let lines:=(←IO.FS.readFile (System.FilePath.mk base / "actions.txt")).splitOn (String.singleton (Char.ofNat 10))
 for line in lines.drop 1 do
   if line.isEmpty then continue
   let nums:=(line.splitOn " ").map String.toNat!
   if nums.length!=10 then throw (IO.userError "bad shape record")
   let s:=nums[0]!
   let h:=CompactXor.makeH (nums.drop 2)
'''.replace('"\\n"','"\\\\n"')+rr[b:]
rr=rr.replace('   if sz==0 || atPos+2+sz>bytes.size then', '   if sz==0 then\n      if sh!=23839 || i!=2 || getWord reps (4*i) 4!=9502720 then throw (IO.userError "unexpected exception")\n      atPos:=atPos+2\n      continue\n   if atPos+2+sz>bytes.size then')
rr=rr.replace('{lo+checked} {checked}', '{hi} {checked}')
rr=rr.replace('\n return 0','\n if shard != 347 || cnt==0 then throw (IO.userError "incomplete shape coverage")\n return 0')
(here/'ScalarRunner.lean').write_text(rr.replace('length!=','length != ').replace('sh!=','sh != ').replace('i!=','i != ').replace(' 4!=',' 4 != '))
print('shapes',len(jobs),'ordinary',sum(r[2] for r in info),'entries',sum(r[3] for r in info),flush=True)
