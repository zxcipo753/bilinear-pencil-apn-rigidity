"""Count actual kernel receipts and the compiled replays separately. Check the local report links."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent
def text(p):return (root/p).read_text()
positive=set();where=set()
for p in (root/'kernel_shards').glob('*.log'):
    statements=set(re.findall(r"'Stratified\.(s\d+r\d+)' does not depend on any axioms",p.read_text()))
    assert len(statements)==int(p.read_text().splitlines()[-1].split()[1])
    assert not positive&statements
    positive|=statements
    for t in statements:
        shape,idx=map(int,t[1:].split('r'));where.add((shape,idx//8192))
assert len(where)==len(positive)==872
expanded={i for p in (root/'kernel').glob('*Sample.log') for i in re.findall(r"'RoundFive.Xor\.(s\d+r\d+)' does not depend on any axioms",p.read_text())}
assert len(expanded)==40
prefix=set()
for f in (root/'kernel_full').glob('K*R*.log'):
    shape,lo=map(int,f.stem[1:].split('R'))
    forms=[l for l in (root/'lean_corpus'/f'S{shape}R{lo}.lean').read_text().splitlines() if l.startswith('theorem ')]
    for line in f.read_text().splitlines():
        a,b,n,h=line.split();a,b=int(a),int(b)
        assert b-a==int(n) and hashlib.sha256('\n'.join(forms[a-lo:b-lo]).encode()).hexdigest()==h
        prefix.update(f's{shape}r{i}' for i in range(a,b))
assert len(prefix)>=16
assert 'onePlaneRemoved' in text('compact_smoke.log')
six=int(text('kernel/Six.log').count('does not depend on any axioms'))
marked=text('marked_six/sample_kernel.log').count('does not depend on any axioms')
mixed=text('marked_six/exception_kernel_final.log')
assert six==4 and marked==16 and mixed.count('does not depend on any axioms')==15
assert all('error:' not in p.read_text() and 'sorryAx' not in p.read_text() for p in list(root.glob('*kernel.log'))+list((root/'marked_six').glob('*kernel*log'))+list(root.glob('PencilRow*.log')))
for p in [root/'REPORT.md',root/'VERIFICATION.md',root/'RIGIDITY.md',root/'BUTTERFLIES.md']:
    if not p.exists():continue
    for link in re.findall(r'\]\(([^)]+)\)',p.read_text()):
        if '://' not in link:assert (p.parent/link).exists(),(p,link)
s=json.loads(text('results.json'))
status=dict(seven_ray_native_cpp_and_compiled_lean=s['native_full'],seven_ray_direct_kernel_distinct=len(positive|expanded|prefix),
  seven_ray_direct_kernel_shards=len(where),seven_ray_kernel_remaining=s['native_full']-len(positive|expanded|prefix),
  six_ray_independent_J_kernel=six,marked_six_ordinary_lean_native=sum(int(l.split()[1]) for l in text('marked_six/lean_native.log').splitlines()),
  marked_six_ordinary_direct_kernel=marked,marked_six_mixed_direct_kernel=1,mixed_kernel_declarations=15,
  finite_pencil_prefixes_checked=sum(len(p.read_text().splitlines()) for p in root.glob('PencilRow*.log')))
assert 'PencilSpectrum.pencilQuotient' in text('pencil_spectrum_kernel.log')
assert 'PencilAxisThree.axisCounts' in text('pencil_axis_three_kernel.log')
assert 'MomentSieve.permutationMomentSieve' in text('moment_sieve_kernel.log')
graph_rows=[tuple(map(int,l.split())) for l in text('pencil_projection_cpp.log').splitlines()[1:]]
image_rows=[tuple(map(int,l.split())) for l in text('pencil_projection.log').splitlines()[1:]]
assert len(graph_rows)==len(image_rows)==12
assert all(g==i[:4] and i[-1]==i[-2] for g,i in zip(graph_rows,image_rows))
assert sum(row[1]<3 for row in graph_rows)==4 and sum(row[-1] for row in graph_rows)==32
status.update(marked_six_ordinary_kernel_remaining=status['marked_six_ordinary_lean_native']-marked,
              three_bit_pencils_excluded_by_span=sum(row[1]<3 for row in graph_rows),
              three_bit_axis_survivors=sum(row[-1] for row in graph_rows),
              three_bit_full_graph_survivors=sum(int(l.split()[3]) for l in text('pencil_fibres.txt').splitlines()[1:]))
print(json.dumps(status,indent=2))
