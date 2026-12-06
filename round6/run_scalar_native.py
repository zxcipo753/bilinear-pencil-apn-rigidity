from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from subprocess import run
import sys
root=Path(__file__).resolve().parent
workers=int(sys.argv[1])
def execute(i):
    path=root/'rankone'/f'native{i}.log'
    with path.with_suffix('.partial').open('w') as out:
        run([str(root/'ScalarRunner'),str(root/'rankone/z4-5'),str(i),str(workers),'0'],stdout=out,check=True)
    lines=path.with_suffix('.partial').read_text().splitlines();assert lines
    path.with_suffix('.partial').replace(path)
    return int(lines[-1].split()[-1])
with ThreadPoolExecutor(workers) as pool:counts=list(pool.map(execute,range(workers)))
assert sum(counts)==477437
print('ordinary scalar-septic certificates checked',sum(counts),'workers',workers)
