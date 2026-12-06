"""Resource-bounded and resumable direct Lean kernel replay of the complete physical corpus."""
import argparse,hashlib,os,shutil,subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--workers',type=int,default=4)
parser.add_argument('--batch',type=int,default=16)
parser.add_argument('--shape',type=int)
parser.add_argument('--shard-start',type=int)
parser.add_argument('--limit',type=int,help='maximum records checked per selected shard, including existing receipts')
args=parser.parse_args()
if args.batch<1 or args.workers<1:parser.error('batch size and workers must be positive')
out=root/'kernel_full';out.mkdir(exist_ok=True)
env={**os.environ,'LEAN_PATH':str(root)+os.pathsep+str(root.parent/'round4')}
lean=os.environ.get('LEAN') or shutil.which('lean') or str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean')
def run(src):
    sh,lo,hi=map(int,src.stem.split('-'))
    if (args.shape is not None and sh!=args.shape) or (args.shard_start is not None and lo!=args.shard_start):return
    target=(root/'lean_corpus'/f'S{sh}R{lo}.lean')
    end=min(hi,lo+args.limit) if args.limit is not None else hi
    scratch=out/f'K{sh}R{lo}.lean'
    receipt=out/f'K{sh}R{lo}.log'
    lines=[x for x in target.read_text().splitlines() if x.startswith('theorem ')]
    assert len(lines)==hi-lo
    start=lo
    if receipt.exists():
        for line in receipt.read_text().splitlines():
            a,b,n,d=line.split()
            assert int(a)==start and int(b)-int(a)==int(n) and int(b)<=hi
            payload='\n'.join(lines[start-lo:int(b)-lo]).encode()
            assert hashlib.sha256(payload).hexdigest()==d
            start=int(b)
    for a in range(start,end,args.batch):
        b=min(a+args.batch,end);chunk=lines[a-lo:b-lo]
        payload='\n'.join(chunk).encode();digest=hashlib.sha256(payload).hexdigest()
        declarations='\n'.join(l+'\n#print axioms '+l.split()[1] for l in chunk)
        scratch.write_text('import BoundaryReflection\nnamespace KernelRun\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+declarations+'\nend KernelRun\n')
        result=subprocess.run([lean,str(scratch)],cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if result.returncode or result.stdout.count('does not depend on any axioms')!=len(chunk):
            scratch.with_suffix('.diagnostic').write_text(result.stdout);raise RuntimeError(str(scratch))
        with receipt.open('a') as f:print(a,b,len(chunk),digest,file=f,flush=True)
    if scratch.exists():scratch.unlink()
    print(sh,lo,end,flush=True)
with ThreadPoolExecutor(max_workers=args.workers) as pool:
    for _ in pool.map(run,sorted((root/'certificates').glob('*.bits'))):pass
