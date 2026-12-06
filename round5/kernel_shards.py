"""Kernel replay of a deterministic cross-section and resumable full source replay.
The cross-section checks one certificate from every non-overlapping binary shard.
"""
from pathlib import Path
import argparse,hashlib,subprocess,os,shutil
from concurrent.futures import ThreadPoolExecutor
base=Path(__file__).resolve().parent
p=argparse.ArgumentParser();p.add_argument('--all',action='store_true');p.add_argument('--workers',type=int,default=4)
p.add_argument('--batch',type=int,default=32);args=p.parse_args()
if args.all:
    import sys
    raise SystemExit(subprocess.call([sys.executable,str(base/'kernel_full.py'),'--workers',str(args.workers),'--batch',str(args.batch)]))
dest=base/'kernel_shards';dest.mkdir(exist_ok=True)
lean=os.environ.get('LEAN') or shutil.which('lean') or str(Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean')
env={**os.environ,'LEAN_PATH':str(base)+os.pathsep+str(base.parent/'round4')}
records=sorted((base/'certificates').glob('*.bits'),key=lambda p:tuple(map(int,p.stem.split('-'))))
def run(job):
    file,n=job;log=dest/(file.stem+'.log')
    if log.is_file():return
    with log.with_suffix('.partial').open('w') as out:
        child=subprocess.run([lean,str(file)],cwd=base,env=env,stdout=out,stderr=subprocess.STDOUT)
    t=log.with_suffix('.partial').read_text()
    if child.returncode or 'error:' in t or 'sorryAx' in t:raise RuntimeError(str(file))
    if not args.all and t.count('does not depend on any axioms')!=n:raise RuntimeError(str(file))
    with log.with_suffix('.partial').open('a') as out:print('checked',n,file=out)
    log.with_suffix('.partial').replace(log)
    print(file.name,n,flush=True)
def batches():
    ls=[]
    def emit(i,ls):
        p=dest/f'Stratified{i}.lean'
        p.write_text('import BoundaryReflection\nnamespace Stratified\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'+''.join(l+'\n#print axioms '+l.split()[1]+'\n' for l in ls)+'end Stratified\n')
        return p,len(ls)
    for j,rec in enumerate(records):
        s,lo,hi=map(int,rec.stem.split('-'))
        src=base/'lean_corpus'/f'S{s}R{lo}.lean'
        if args.all:yield src,hi-lo;continue
        offset=int.from_bytes(hashlib.sha256(rec.stem.encode('ascii')).digest()[:4],'big')%(hi-lo)
        found=None
        with src.open() as f:
            for line in f:
                if line.startswith(f'theorem s{s}r{lo+offset} '):found=line.strip();break
        assert found and 'boundary_certificate%' in found
        ls.append(found)
        if len(ls)==args.batch:
            yield emit(j,ls);ls=[]
    if ls:yield emit(len(records),ls)
with ThreadPoolExecutor(max_workers=args.workers) as ex:
    for result in ex.map(run,batches()):pass
