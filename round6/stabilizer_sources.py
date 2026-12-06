from pathlib import Path
p=Path(__file__).resolve().parent;d=p/'pencil';out=d/'stabilizer_lean';out.mkdir(exist_ok=True)
st={int(a[0]):[int(z) for z in a[2:]] for l in (d/'space_stabilizers.tsv').read_text().splitlines() if (a:=l.split())}
assert len(st)==76
def closure(bs):
    w=[0]
    for b in bs:w+=[z^b for z in w]
    return sorted(w)
head='import StabilizerCount\nnamespace StabilizerCertificates\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
names=[]
for i,l in enumerate((d/'classes.txt').read_text().splitlines()):
    arr=l.split();r=int(arr[0]);w=closure(list(map(int,arr[1:r+1])));k=sum(w[1<<j]<<(16*j) for j in range(r))
    num=lambda key:int(arr[arr.index(key)+1])
    gs=st[k];assert len(gs)==num('stabilizer') and len(gs)*num('space_orbit')==20160
    vals=[num(f) for f in ['span_labelled','no_mutual','span_orbits','usable_orbits']]
    names.append([r,len(gs),*vals])
    statement=f'theorem orbit{i} : StabilizerCount.certificate {k} {r} {gs} '+ ' '.join(map(str,vals))+'=true := by decide +kernel'
    (out/f'Group{i}.lean').write_text(head+statement+f'\n#print axioms orbit{i}\nend StabilizerCertificates\n')
s=head+'def counts : List (List Nat) := '+str(names)+'\n'
for r,alls,usable,o,n in [(3,401909760,0,19946,0),(4,21405081600,4281984000,1061760,212400)]:
    s+=f'''theorem totals{r} : (let rows:=counts.filter (fun w=>w[0]! == {r})
 (rows.map (fun w=>(20160/w[1]!)*w[2]!)).sum=={alls} &&
 (rows.map (fun w=>(20160/w[1]!)*w[3]!)).sum=={usable} &&
 (rows.map (fun w=>w[4]!)).sum=={o} && (rows.map (fun w=>w[5]!)).sum=={n})=true := by decide +kernel
#print axioms totals{r}
'''
(out/'Totals.lean').write_text(s+'end StabilizerCertificates\n')
