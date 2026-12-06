"""Rebuild concrete Lean proof terms from the per-representative compact plane bitsets.
Each successful call stores the unchanged Lean kernel output. --all streams and discards
expanded source after each checked batch, while retaining the compressed inputs and receipts.
"""
from pathlib import Path
import argparse
import os
import struct
import sys
sys.dont_write_bytecode=True
import subprocess
import shutil
from concurrent.futures import ThreadPoolExecutor
import numpy as np

root = Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'round4'))
from audit_cubic import M,P,X,probes,image
from gram_cert import descriptors,normals
from actions import J,K,emb,theta,shapes,form

def plane_list():
    orbits=set()
    for a in range(1,256):
        for b in range(a+1,256):
            c=a^b
            if c<=b:continue
            images=[]
            for j in range(5):
                h=P[51*j][3]
                v=sorted(int(M[h,z]) for z in (a,b,c))
                images.append(256*v[0]+v[1])
            orbits.add(min(images))
    assert len(orbits)==2159
    return sorted(orbits)
planes=plane_list()
def read_cases(shape,positions):
    count=(root/f'orbits-{shape}.bin').stat().st_size//4
    data=np.memmap(root/f'orbits-{shape}.bin',dtype='<u4',mode='r')
    needs={}
    for i in positions:
        assert 0<=i<count
        needs.setdefault(i//8192*8192,set()).add(i)
    hcoeff,H=form(shape)
    for begin,indices in sorted(needs.items()):
        end=min(count,begin+8192)
        src=root/'certificates'/f'{shape}-{begin}-{end}.bits'
        raw=src.read_bytes();cursor=0
        for i in range(begin,max(indices)+1):
            off=struct.unpack_from('<H',raw,cursor)[0]
            if i in indices:
                assert off, (shape,i,'no XOR certificate')
                span=int.from_bytes(raw[cursor+2:cursor+2+off],'little')
                ws=[]
                while span:
                    bit=span&-span
                    ws.append(planes[bit.bit_length()-1]);span-=bit
                p,q,r,t=[int(emb[(int(data[i])>>j)&255]) for j in (0,8,16,24)]
                coeffs=[p^int(M[theta,r]),int(P[16][p]^M[theta,P[16][r]]),
                        q^int(M[theta,t]),int(P[16][q]^M[theta,P[16][t]])]
                yield f's{shape}r{i}',list(zip(J,map(int,hcoeff)))+list(zip([21,81,76,196],coeffs)),ws
            cursor+=2+off

def six_cases():
    shapes6={int(z[0]):list(zip(J,map(int,z[3:]))) for l in (root/'six_cores.txt').read_text().splitlines() if (z:=l.split())}
    for l in (root/'six_xor.txt').read_text().splitlines():
        s,*ws=map(int,l.split())
        yield f'six{s}',shapes6[s],ws

def emit(case):
    name,terms,ws=case
    terms=[(e,c) for e,c in terms if c]
    lut=np.zeros(256,dtype=np.uint8)
    for e,c in terms:lut^=M[c,P[e]]
    rows=[]
    for w in ws:
        a,b=divmod(w,256);f,g=descriptors(lut,w)
        va=lut^lut[X^a]^lut[X^b]^lut[X^a^b]
        n,m=normals[tuple(sorted(set((va^va[0]).tolist())))]
        rows.append(a+(b<<8)+(n<<16)+(m<<24)+(f<<32)+(g<<73))
    return (f'theorem {name} : verify {hex(int.from_bytes(lut.tobytes(),"little"))} ['+
        ','.join(f'({e},{c})' for e,c in terms)+'] ['+','.join(map(hex,rows))+
        '] = true := by decide +kernel\n#print axioms '+name+'\n')

def check_cases(label,cases,keep,lean):
    target=root/'kernel';target.mkdir(exist_ok=True)
    src=target/f'{label}.lean';log=src.with_suffix('.log')
    lines=[emit(c) for c in cases]
    src.write_text('import DirectionProof\nnamespace RoundFive.Xor\nopen DirectionProof\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'+''.join(lines)+'end RoundFive.Xor\n')
    env={**os.environ,'LEAN_PATH':str(root.parent/'round4')}
    with log.with_suffix('.partial').open('w') as out:
        proc=subprocess.run([lean,str(src)],cwd=root,env=env,stdout=out,stderr=subprocess.STDOUT)
    report=log.with_suffix('.partial').read_text()
    if proc.returncode or report.count('does not depend on any axioms')!=len(lines):
        raise RuntimeError(f'kernel error in {src}, see {log.with_suffix(".partial")}')
    log.with_suffix('.partial').replace(log)
    if not keep:src.unlink()
    return len(lines)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    g=ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--all',action='store_true');g.add_argument('--six',action='store_true')
    g.add_argument('--sample',type=int,help='number per shape (deterministic, spread among available shards)')
    g.add_argument('--shape',type=int,choices=shapes)
    ap.add_argument('--start',type=int,default=0);ap.add_argument('--stop',type=int)
    ap.add_argument('--batch',type=int,default=8);ap.add_argument('--workers',type=int,default=1)
    ap.add_argument('--keep-expanded',action='store_true')
    args=ap.parse_args()
    lean=os.environ.get('LEAN') or shutil.which('lean') or str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean')
    def jobs():
        if args.six:
            yield 'Six',six_cases()
            return
        for sh in ([args.shape] if args.shape else shapes):
            n=(root/f'orbits-{sh}.bin').stat().st_size//4
            if args.sample:
                complete=sorted([(int(a.stem.split('-')[1]),int(a.stem.split('-')[2])) for a in (root/'certificates').glob(f'{sh}-*.bits')])
                intervals=np.array(complete)
                points=[int(intervals[j*(len(intervals)-1)//max(1,args.sample-1)][0])+j%7 for j in range(args.sample)]
            else:points=range(args.start,min(n,args.stop if args.stop is not None else n))
            for offset in range(0,len(points),args.batch):
                ix=points[offset:offset+args.batch]
                label=f'S{sh}R{ix[0]}to{ix[-1]}'+('Sample' if args.sample else '')
                if (root/'kernel'/f'{label}.log').exists():continue
                yield label,read_cases(sh,ix)
    def execute(job):
        label,cases=job
        n=check_cases(label,cases,args.keep_expanded or not args.all,lean)
        print(label,n,flush=True)
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        # bounded queue keeps a complete replay independent of the number of shards
        from collections import deque
        tasks=deque()
        for job in jobs():
            tasks.append(pool.submit(execute,job))
            if len(tasks)>=2*args.workers:tasks.popleft().result()
        for task in tasks:task.result()
