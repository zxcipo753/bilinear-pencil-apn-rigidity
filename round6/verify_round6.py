"""Audit all stored receipts, the correspondence of both computations, and the residual orbit counts."""
import argparse,hashlib,json,re,struct
from pathlib import Path
from collections import defaultdict
p=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--progress',action='store_true');args=ap.parse_args()
def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1<<20),b''):h.update(block)
    return h.hexdigest()
dirs=['pencil/kernel','pencil/normal_lean','pencil/prefix_lean','pencil/label_lean',
      'pencil/ledger_lean','pencil/stabilizer_lean','pencil/signature_lean','pencil/terminal_lean','rankone/exception_lean','rankone/roots_lean']
def proofs(src,log):
    s=src.read_text();t=log.read_text()
    assert 'error:' not in t and 'sorryAx' not in t and 'failed' not in t,(src,log)
    names=re.findall(r'^#print axioms (\w+)\s*$',s,re.M)
    for n in names:
        ok=re.search(r"'(?:[^'\n]*\.)?"+n+r"' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",t)
        assert ok and set((ok.group(2) or '').split(', '))<={'','propext','Classical.choice','Quot.sound'},(src,n)
    return len(names),t.count('does not depend on any axioms')
tallies={};receiptHashes=hashlib.sha256();missing=0
for group in dirs:
    files=sorted((p/group).glob('*.lean'));current=0;decl=0;axfree=0
    for src in files:
        log=src.with_suffix('.log')
        if not log.is_file():missing+=1;continue
        count,free=proofs(src,log)
        assert count>0,src
        assert log.stat().st_mtime_ns>=src.stat().st_mtime_ns,(src,'receipt predates source')
        record=f'{src.relative_to(p)} {sha(src)} {sha(log)}\n';receiptHashes.update(record.encode())
        current+=1;decl+=count;axfree+=free
    tallies[group]=dict(sources=len(files),receipts=current,declarations=decl,no_axioms=axfree)
if args.progress:
    print(json.dumps(tallies,indent=1));raise SystemExit()
assert missing==0,('unverified shards',missing)
for src in p.rglob('*.lean'):
    body=src.read_bytes()
    assert re.search(rb'\b(?:sorry|admit|native_decide)\b|(?m:^\s*(?:private\s+)?axiom\s+)',body) is None, src
modules={'Diagonal':'pencil/diagonal_kernel.log','Hyperplanes':'pencil/normals_kernel.log','PlaneRules':'pencil/plane_rules_kernel.log',
 'DiagonalPartition':'pencil/diagonal_span_kernel.log','AlternatingRadical':'pencil/alternating_kernel.log','ScalarDiagonal':'pencil/scalar_kernel.log',
 'AllWidthDiagonal':'pencil/all_width_kernel.log','FromCertificate':'pencil/from_certificate_kernel.log',
 'Transport':'pencil/transport_soundness.log','FiniteSearch':'pencil/search_soundness.log','PencilFour':'pencil/four_kernel.log',
 'NormalCover':'pencil/normal_module_kernel.log','PrefixOrbits':'pencil/prefix_kernel.log','PrefixMatching':'pencil/matching_dp_kernel.log',
 'SharpFour':'pencil/sharp_kernel.log','ThreeDiagonal':'pencil/three_kernel.log','SixIndependent':'six/core_kernel.log','SepticException':'rankone/exception_kernel.log',
 'SepticBinding':'rankone/exception_binding_kernel.log'}
mod={}
for name,log in modules.items():
    src=p/f'{name}.lean';lp=p/log
    mod[name]=proofs(src,lp)
    assert mod[name][0]>0
    receiptHashes.update(f'{name} {sha(src)} {sha(lp)}\n'.encode())
def audit_corpus(folder,manifest,rankone):
    stats=defaultdict(lambda:[0,0,0]);facts={};native={}
    root=p/folder
    for row in json.loads((root/manifest).read_text()):
        if rankone:
            s,n,w,e,expected,src=row;a=0;b=n;name=f'{s}-0-{n}';f=root/'lean'/f'R{s}.lean'
        else:
            name,n,e,expected,src=row;s,a,b=map(int,name.split('-'));w=n;f=root/'lean'/f'R{s}_{a}.lean'
        assert (b-a)==n and facts.get((s,a,b)) is None
        bitmap=root/'certificates'/f'{name}.bits';assert sha(bitmap)==expected and sha(f)==src
        records=(root/'audit'/f'{name}.txt').read_text().splitlines()
        assert tuple(map(int,records[0].split()))==(s,a,b,w,e)
        assert len(records)==1+(n-w)
        if n-w:assert (s,a,records[1])==(23839,0,'pending 2 9502720')
        facts[s,a,b]=w
        for j,c in enumerate((n,w,e)):stats[s][j]+=c
    home=p/'rankone' if rankone else p/'six'
    for f in home.glob('native*.log'):
        for row in f.read_text().splitlines():
            s,a,b,w,_=map(int,row.split());assert (s,a,b) not in native;native[s,a,b]=w
    assert native==facts
    return {'shards':len(facts),'orbits':sum(a[0] for a in stats.values()),'ordinary':sum(a[1] for a in stats.values()),
            'selected_planes':sum(a[2] for a in stats.values())}
six=audit_corpus('six','lean/manifest.json',False)
scalar=audit_corpus('rankone/z4-5','lean/manifest.json',True)
assert six['ordinary']==282127 and six['selected_planes']==98877567
assert scalar['ordinary']==477437 and scalar['selected_planes']==166373382
samples=sum(proofs(src,src.with_suffix('.log'))[0] for src in (p/'six/lean').glob('Sample*.lean'));assert samples==36
raw=[tuple(map(int,l.split())) for l in (p/'rankone/counts.tsv').read_text().splitlines()[1:]]
direct=[tuple(map(int,l.split()))[:-1] for l in (p/'rankone/direct.log').read_text().splitlines() if l[0].isdigit()]
assert raw==direct
gap=[int(line.split()[-1]) for line in (p/'six/orbit_independent.log').read_text().splitlines() if ' rank2 S ' in line]
gap2=[int(line.split()[4]) for line in (p/'six/gap.log').read_text().splitlines() if line[0].isdigit()]
assert gap==gap2 and sum(gap)==1085431421
keys=[(int(r.split()[0]),int(r.split()[2]),int(r.split()[3])) for r in (p/'pencil/space_witness.tsv').read_text().splitlines()]
assert len(keys)==len(set(keys))==950
assert (p/'pencil/span_classes.bin').stat().st_size==1081706*8 and (p/'pencil/usable.bin').stat().st_size==212400*8
assert (p/'pencil/post_reps.bin').stat().st_size==10321*8 and (p/'pencil/label_witness.bin').stat().st_size==248432*24
for tag in ('all','usable'):assert (p/f'pencil/diagonal_ranks_{tag}.log').read_bytes()==(p/f'pencil/diagonal_ranks_independent_{tag}.log').read_bytes()
assert (p/'pencil/direct_certificates_summary.log').read_text().strip()=='212400 representatives 74330314 nodes 464 offsets passing unary tests 0 APN'
assert (p/'pencil/offsets_total.log').read_text().strip()=='212400 pencils nodes 28413648 surviving offsets 0'
assert (p/'pencil/post_direct_summary.log').read_text().strip()=='10321 representatives 3595916 nodes 23 offsets passing unary tests 0 APN'
ddt={int(r.split()[0]):int(r.split()[1]) for r in (p/'pencil/opened_pair_counts.log').read_text().splitlines()}
assert ddt=={4:224,8:240}
assert str(ddt) in (p/'pencil/opened_checks.log').read_text()
assert len((p/'pencil/opened_witnesses.tsv').read_text().splitlines())==465
assert len((p/'pencil/exceptions.txt').read_text().splitlines())==464
assert len((p/'pencil/post_exceptions.txt').read_text().splitlines())==23
signs=json.loads((p/'rankone/z4-5/branch_proofs.json').read_text())
assert len(signs)==64 and sum(len(r[1]) for r in signs)==22597
assert tallies['rankone/exception_lean']['no_axioms']==64
assert tallies['pencil/kernel']['declarations']==10321
assert tallies['pencil/terminal_lean']['declarations']==464
assert tallies['rankone/roots_lean']['declarations']==347
assert tallies['pencil/normal_lean']['declarations']==1272
assert tallies['pencil/stabilizer_lean']['declarations']==78
assert tallies['pencil/signature_lean']['declarations']==77
assert tallies['pencil/label_lean']['declarations']==930
sentinels={'pencil/independent.log':'span classes 1081706 labelled 21806991360 usable classes 212400 labelled 4281984000',
 'pencil/signatures.log':'distinguished spaces 76','rankone/flag_independent.log':'distinct septic orbit minima 347',
 'pencil/links.log':'248432 checked transports','pencil/dillon_control.log':'Dillon open delta 2'}
for f,content in sentinels.items():assert content in (p/f).read_text()
summary={'half_width':4,'pencil_apn_offsets':0,'pencil_gl_classes_after_corank_and_span':1081706,'pencil_gl_classes_after_mutual_test':212400,
'pencil_two_sided_representatives':10321,'terminal_collisions':464,'attained_minimum_differential_uniformity':4,'terminal_opened_differential_distribution':ddt,'control_dimension_six_diagonal_collisions':32,
'cubic_six_rank2J_rank1S':six,'scalar_z4_5':scalar,'scalar_exception_branch_count':64,'scalar_exception_product_terms':22597,
'projective_scalar_J_shapes':sum(r[1] for r in raw),'all_rank1J_orbits':sum(sum(r[2:]) for r in raw),
'all_z_rank1J_rank_S_le_1':sum(sum(r[2:4]) for r in raw),'rank1J_complementary_open_z0_to_3':sum(r[3] for r in raw[:4]),
'six_ray_open_rank2S':{'rank1J':raw[6][4],'rank2J':sum(gap),'total':raw[6][4]+sum(gap)},
'ordinary_direct_six_kernel_samples':samples,'kernel_groups':tallies,'kernel_modules':mod,'receipt_digest_sha256':receiptHashes.hexdigest()}
# Pin reused mathematical source modules as well as the new receipt bundle.
source_roots=[p,p.parent/'round5',p.parent/'round4']
external={}
seen=set()
def include_deps(src):
    if src in seen:return
    seen.add(src)
    if src.parent!=p:external[str(src.relative_to(p.parent))]=sha(src)
    for modname in re.findall(r'^import ([\w.]+)',src.read_text(),re.M):
        name=Path(*modname.split('.')).with_suffix('.lean')
        dep=next((d/name for d in source_roots if (d/name).is_file()),None)
        if dep is not None:include_deps(dep)
for src in p.glob('*.lean'):include_deps(src)
for f in ('round5/boundary_scan.cpp','round5/check_boundary.cpp','round4/cubic_sieve.cpp'):
    external[f]=sha(p.parent/f)
summary['read_only_dependency_sha256']=dict(sorted(external.items()))
(p/'RESULTS.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=1))
