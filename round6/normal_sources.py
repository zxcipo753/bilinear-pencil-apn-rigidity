from pathlib import Path
from collections import defaultdict
p=Path(__file__).resolve().parent;d=p/'pencil';dst=d/'normal_lean';dst.mkdir(exist_ok=True)
w=defaultdict(list)
for ln in (d/'space_witness.tsv').read_text().splitlines():
    s,weight,r,raw,ref,g=map(int,ln.split());w[s].append((r,raw,ref,g))
prefix=[list(map(int,ln.split())) for ln in (d/'prefixes.txt').read_text().splitlines()]
header='import NormalCover\nnamespace SixNormalCertificates\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
assert len(prefix)==322 and sum(len(v) for v in w.values())==950
for j,(s,wt) in enumerate(prefix):
    rows=w[s];small=sum(r==3 for r,*_ in rows);big=len(rows)-small
    assert len({raw for r,raw,ref,g in rows})==len(rows)
    stmt=f'theorem prefix{j} : (NormalCover.validPrefix {s} && NormalCover.prefixCount {s} == {small+65536*big})=true := by decide +kernel\n#print axioms prefix{j}\n'
    for l,(r,raw,ref,g) in enumerate(rows):
        stmt+=f'theorem space{j}n{l} : NormalCover.spaceWitness {s} {r} {raw} {ref} {g} = true := by decide +kernel\n#print axioms space{j}n{l}\n'
    (dst/f'Prefix{j}.lean').write_text(header+stmt+'end SixNormalCertificates\n')
