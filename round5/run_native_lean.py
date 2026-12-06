"""Exhaustive replay of exactly the Lean predicate used by the generated obligations, compiled normally."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess, sys, time
base=Path(__file__).resolve().parent
workers=int(sys.argv[1]) if len(sys.argv)>1 else 14
out=base/'lean_native';out.mkdir(exist_ok=True)
def worker(i):
    start=time.monotonic()
    p=out/f'w{i}of{workers}.txt'
    with p.with_suffix('.partial').open('w') as f:
        subprocess.run([str(base/'CompactRunner'),str(base),str(i),str(workers),'0'],stdout=f,check=True)
    p.with_suffix('.partial').replace(p)
    return i,round(time.monotonic()-start,2)
with ThreadPoolExecutor(max_workers=workers) as pool:
    for i,t in pool.map(worker,range(workers)):print('worker',i,'seconds',t,flush=True)
