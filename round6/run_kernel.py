"""Run checked finite obligations in independent Lean processes with resumable, validated receipts."""
import argparse,os,re,subprocess
from pathlib import Path
from functools import lru_cache
from concurrent.futures import ThreadPoolExecutor
p=argparse.ArgumentParser()
p.add_argument('pattern');p.add_argument('workers',type=int);args=p.parse_args()
root=Path(__file__).resolve().parent
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[root,root.parent/'round5',root.parent/'round4'])))
@lru_cache(maxsize=None)
def newest_dependency(src):
    latest=src.stat().st_mtime_ns
    for mod in re.findall(r'^import ([\w.]+)$',src.read_text(),re.M):
        rel=Path(*mod.split('.'))
        for folder in (root,root.parent/'round5',root.parent/'round4'):
            dep=(folder/rel).with_suffix('.lean')
            if dep.exists():
                latest=max(latest,newest_dependency(dep))
                compiled=dep.with_suffix('.olean')
                if compiled.exists():latest=max(latest,compiled.stat().st_mtime_ns)
                break
    return latest
def run(src):
    dst=src.with_suffix('.log');lines=[l.split()[-1] for l in src.read_text().splitlines() if l.startswith('#print axioms')]
    def valid(t):
        return 'error:' not in t and 'sorryAx' not in t and all(re.search(r"'(?:[^'\n]*\.)?"+re.escape(name)+r"' (?:does not depend on any axioms|depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound|, )+\])",t) for name in lines)
    if dst.is_file() and dst.stat().st_mtime_ns>=newest_dependency(src) and valid(dst.read_text()):return
    tmp=src.with_suffix('.partial')
    with tmp.open('w') as f:
        result=subprocess.run([str(lean),str(src)],env=env,cwd=root,stdout=f,stderr=subprocess.STDOUT)
    if result.returncode or not valid(tmp.read_text()):raise RuntimeError(str(src))
    tmp.replace(dst);print(src.name,len(lines),flush=True)
files=sorted(root.glob(args.pattern))
assert files
with ThreadPoolExecutor(args.workers) as pool:list(pool.map(run,files))
