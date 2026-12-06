"""Check pointed-shape flags and strictly match every formal record and exception to the native ledgers."""
from actions import ROOT,emb,K,M,invemb
import numpy as np
from hashlib import sha256
from pathlib import Path
d=ROOT/'marked_six'
inc={}
for z in range(1,65536):
    a=int(emb[z&255]);b=int(emb[z>>8])
    # Use the minimum of the raw E-byte pair among all nonzero output scalars.
    canon=min(256*int(M[s,b])+int(M[s,a]) for s in K[1:])
    inc[z]=canon
assert len(set(inc.values()))==4369
full={};runs={}
for f in ['scan.log','check.log']:
    records={}
    for l in (d/f).read_text().splitlines():
        z=list(map(int,l.split()[:5]));records[z[0]]=z[1:]
    runs[f]=records
assert runs['scan.log']==runs['check.log']
ok=dict(tuple(map(int,l.split())) for l in (d/'lean_native.log').read_text().splitlines())
total=entries=0;skip=[]
for l in (d/'shapes.txt').read_text().splitlines():
    lab,s,mark,n,*cs=map(int,l.split());reps=np.fromfile(d/f'orbits-{lab}.bin',dtype='<u4')
    assert all((int(z)&65535)==0 for z in reps) and len({inc[int(z)>>16] for z in reps})==len(reps)==4369
    binary=(d/'certificates'/f'{lab}-0-4369.bits').read_bytes();at=0;mass=0;directions=0
    lines=iter((d/f'Cases{lab}.lean').read_text().splitlines()[4:])
    for i,k in enumerate(reps):
        n=int.from_bytes(binary[at:at+2],'little')
        w=int.from_bytes(binary[at+2:at+2+n],'little');at+=2+n
        if not w:skip.append((lab,i,int(k)));continue
        assert next(lines)==f'theorem s{lab}r{i} : (marked_certificate% {lab} {int(k)} {hex(w)})=true := by decide +kernel'
        mass+=1;directions+=w.bit_count()
    assert list(lines)==['end MarkedSix.Corpus'] and at==len(binary)
    assert runs['scan.log'][lab]==[0,4369,mass,directions] and ok[lab]==mass
    total+=mass;entries+=directions
assert skip==[(12770,10,9502720)]
print('raw projective normalization exact for every shape; finite XOR obligations',total,'selected plane entries',entries,'moment exceptions',skip)
