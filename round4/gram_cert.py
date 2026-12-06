"""Translate direction witnesses to two 41-bit affine forms for axiom-free Gram checks."""
from pathlib import Path
from itertools import combinations
import sys
import numpy as np
from audit_cubic import read,base,M,P,lo,X
planes={}
def descriptors(lut,ab):
    a,b=divmod(ab,256);va=lut^lut[X^a]^lut[X^b]^lut[X^a^b]
    c=int(va[0]);s=tuple(sorted(set((va^c).tolist())))
    if s not in normals:
        ns=[n for n in range(1,256) if all(not ((n&z).bit_count()%2) for z in s)]
        assert len(ns)==3;normals[s]=ns[:2]
    if ab not in planes:planes[ab]=[int(z[0]^z[a]^z[b]^z[a^b]) for z in lo]
    def form(n):
        key=(ab,n)
        if key not in forms:
            forms[key]=sum(((u&n).bit_count()%2)<<(i+1) for i,u in enumerate(planes[ab]))
        return forms[key]|(1^((n&c).bit_count()%2))
    return [form(n) for n in normals[s]]
normals={};forms={}
def generate(files='both'):
    header='''import Init
namespace GramCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/- Counts are base 1024 digits. Each sum below has fewer than 1024 summands,
  so its digits count outer-product entries with no carry. -/
def spread (stride : Nat) : Nat → Nat → Nat
 | 0, _ => 0
 | k+1, n => n%2 + ((spread stride k (n/2)) <<< stride)
def prodMask (code : Nat) := spread 10 41 (code%2^41) * spread 410 41 (code/2^41)
def G (s i j : Nat) := (s >>> (10*(i+41*j)))%2
def verify (rows : List Nat) :=
 let s := rows.foldl (fun a w => a + prodMask w) 0
 rows.length < 1024 && G s 0 0 == 1 && ((List.range 40).all fun k =>
    let i:=k+1
    (G s i 0 + G s 0 i + G s i i)%2 == 0 &&
    ((List.range k).all fun t => G s i (t+1) == G s (t+1) i))
'''
    tables={int(t.split()[0]):list(map(int,t.split()[3:])) for t in read('block_orbits.txt')[1:]}
    for typ in ('block','cubic') if files=='both' else (files,):
        src=read(typ+'_xor_certificates.txt')
        prefix='sector' if typ=='block' else 'sparse'
        lines=[]; inventory=[]
        for i,line in enumerate(src):
            z=list(map(int,line.split()))
            if typ=='block':
                key=z[0];ws=z[1:]
                lut=np.zeros(256,dtype=np.uint8)
                for e,c in zip((21,81,76,196),tables[key]):lut^=M[c,P[e]]
                label='r'+str(key)
            else:
                e,f,j=z[:3];ws=z[3:]
                lut=P[e]^(M[P[j][3],P[f]] if f else 0)
                label=f'e{e}_{f}_{j}'
            packed=[(a+(b<<41)) for a,b in (descriptors(lut,ab) for ab in ws)]
            name=prefix+'_'+label
            lines.append('theorem '+name+' : verify ['+','.join(map(hex,packed))+'] = true := by decide +kernel\n#print axioms '+name+'\n')
            inventory.append((name,len(packed)))
        out=base/(typ.title()+'Gram.lean')
        out.write_text(header+''.join(lines)+'end GramCertificate\n')
if __name__=='__main__':generate(sys.argv[1] if len(sys.argv)>1 else 'both')
