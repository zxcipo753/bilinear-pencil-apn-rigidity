"""Emit the finite Lean obligations without expanding per-plane field descriptors."""
from pathlib import Path
import sys,struct
import numpy as np
from actions import shapes,form,J,ROOT
from kernel_replay import planes
def make_data():
 s='import CompactXor\nnamespace CompactXor\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
 # NewPlane already checks nonzero valid directions; the analytic result is independent of ordering.
 chunks=[]
 for i in range(0,len(planes),128):
    name='p'+str(i);s+=f'def {name} : List Nat := {planes[i:i+128]}\n';chunks.append(name)
 s+='def allPlanes := (List.flatten ['+','.join(chunks)+']).toArray.map newPlane\n'
 cs=[]
 for sh in shapes:
    c,H=form(sh);s+=f'def h{sh} := makeH {list(map(int,c))}\n'
 s+='def verify (h : ByteArray) (z bits : Nat) := checkPlanes allPlanes (makeLut h z) bits\n'
 s+='#print axioms verify\nend CompactXor\n'
 (ROOT/'CompactData.lean').write_text(s)
def serialize():
 dest=ROOT/'lean_corpus';dest.mkdir(exist_ok=True)
 for sh in shapes:
    reps=np.memmap(ROOT/f'orbits-{sh}.bin',dtype='<u4',mode='r')
    for src in sorted((ROOT/'certificates').glob(f'{sh}-*.bits')):
        _,lo,hi=map(int,src.stem.split('-'))
        out=dest/f'S{sh}R{lo}.lean'
        data=src.read_bytes();cursor=0
        with out.with_suffix('.partial').open('w') as f:
            f.write('import BoundaryReflection\nnamespace BoundaryKernel.Corpus\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n')
            for i in range(lo,hi):
                n=int.from_bytes(data[cursor:cursor+2],'little')
                assert n
                v=int.from_bytes(data[cursor+2:cursor+2+n],'little');cursor+=2+n
                f.write(f'theorem s{sh}r{i} : (boundary_certificate% {sh} {int(reps[i])} {hex(v)}) = true := by decide +kernel\n')
            assert cursor==len(data)
            f.write('end BoundaryKernel.Corpus\n')
        out.with_suffix('.partial').replace(out)
    print(sh,len(reps),flush=True)
if __name__=='__main__':
 if 'corpus' in sys.argv:serialize()
 else:make_data()
