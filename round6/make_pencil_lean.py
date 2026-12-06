from pathlib import Path
import struct,collections
p=Path(__file__).resolve().parent;d=p/'pencil';dest=d/'kernel';dest.mkdir(exist_ok=True)
ps=[v[0] for v in struct.iter_unpack('<Q',(d/'post_reps.bin').read_bytes())]
extras=collections.defaultdict(list)
for line in (d/'post_exceptions.txt').read_text().splitlines():
    j,b,q,w=map(int,line.split());assert b==ps[j];extras[j].append((q,w))
planes=[(a,b,a^b) for a in range(1,16) for b in range(a+1,16) if b<a^b]
order=[0,1,2,4,8,3,5,6,7,9,10,12,11,13,14,15]
def stages(k):
    out=[]
    from itertools import combinations
    for a,b,c in combinations(order[:k],3):
        if a^b^c==order[k]:
            j=next(i for i,t in enumerate(planes) if a^b in t and a^c in t)
            out.append((j<<12)|(a<<8)|(b<<4)|c)
    return out
head='''import Init
namespace PencilFour
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def nib (v i : Nat) := (v >>> (4*i)) % 16
def lin (m x : Nat) := (if x%2==0 then 0 else m%16) ^^^ (if (x>>>1)%2==0 then 0 else nib m 1) ^^^
  (if (x>>>2)%2==0 then 0 else nib m 2) ^^^ (if (x>>>3)%2==0 then 0 else nib m 3)
def tensor (p x y : Nat) := (if x%2==0 then 0 else lin p y) ^^^
  (if (x>>>1)%2==0 then 0 else lin (p>>>16) y) ^^^ (if (x>>>2)%2==0 then 0 else lin (p>>>32) y) ^^^
  (if (x>>>3)%2==0 then 0 else lin (p>>>48) y)
def range := List.range 16
def pk (xs : List Nat) (w : Nat) := xs.foldr (fun v s=>(s<<<w)+v) 0
def ts (p : Nat) := pk (range.map fun a=>tensor p a a) 4
def ks (p : Nat) := pk (range.map fun a=>(range.find? (fun k=>k != 0 && tensor p k a==0)).getD 0) 4
def cs (p k : Nat) := pk (range.map fun a=>tensor p a (nib k a)) 4
def validK (p ks : Nat) := range.all fun a=> a==0 || (nib ks a !=0 && range.all fun k=>
   (tensor p k a==0)==(k==0 || k==nib ks a))
'''
head+='def planes : List Nat := '+str([a+16*b+256*c for a,b,c in planes])+'\n'
head+='def stages : List (Nat × List Nat) := ['+','.join(f'({order[i]},{stages(i)})' for i in range(5,16))+']\n'
head+='''
def geomOK := planes.length==35 && planes.zipIdx.all (fun (w,i)=>
 let a:=nib w 0;let b:=nib w 1;let c:=nib w 2
 0<a && a<b && b<c && a^^^b==c && (planes.take i).all (fun z=>z != w)) &&
 (stages.zipIdx.all fun ((s,rs),j)=>rs.all fun r=>
 let p:=planes[r>>>12]!
 let a:=nib r 0;let b:=nib r 1;let c:=nib r 2
 let v:=[nib p 0,nib p 1,nib p 2]
 a^^^b^^^c==s && v.contains (a^^^b) && v.contains (a^^^c) &&
 ([0,1,2,4,8]++((stages.take j).map Prod.fst)).contains a &&
 ([0,1,2,4,8]++((stages.take j).map Prod.fst)).contains b &&
 ([0,1,2,4,8]++((stages.take j).map Prod.fst)).contains c)
theorem geometry : geomOK=true := by decide +kernel
def forbidden (t c w : Nat) :=
 let a:=nib w 0;let b:=nib w 1;let z:=nib w 2
 let e:=nib t a^^^nib t b^^^nib t z
 [0,nib c a,nib c b,nib c z,e,e^^^nib t a,e^^^nib t b,e^^^nib t z].foldl
  (fun m v=>m ||| (1<<<v)) 0
def shiftMask (m x : Nat) :=
 let m:=if x%2==0 then m else ((m&&&0xaaaa)>>>1)|||((m&&&0x5555)<<<1)
 let m:=if (x>>>1)%2==0 then m else ((m&&&0xcccc)>>>2)|||((m&&&0x3333)<<<2)
 let m:=if (x>>>2)%2==0 then m else ((m&&&0xf0f0)>>>4)|||((m&&&0x0f0f)<<<4)
 if (x>>>3)%2==0 then m else (m>>>8)|||((m%256)<<<8)
def tables (t c : Nat) := pk (planes.map fun p=>pk (range.map (shiftMask (65535^^^forbidden t c p))) 16) 256
def opts (q tab : Nat) : List Nat → Nat → Nat
 | [],w=>w
 | r::rs,w=>if w==0 then 0 else
   let s:=nib q (nib r 0)^^^nib q (nib r 1)^^^nib q (nib r 2)
   opts q tab rs (w &&& ((tab >>> (256*(r>>>12)+16*s))%65536))
def high (p q z : Nat) :=
 let x:=z/16;let y:=z%16
 (16*(tensor p x y^^^nib q x))+(tensor p y x^^^nib q y)
def hit (p q w : Nat) :=
 let h:=w%256;let x:=(w>>>8)%256;let y:=(w>>>16)%256
 h != 0 && x != y && x^^^h != y &&
 high p q x ^^^ high p q (x^^^h) == high p q y ^^^ high p q (y^^^h)
def branches (w : Nat) (test : Nat→Bool) : Nat → Nat → Bool
 | 0,_=>true
 | n+1,j=>if (w>>>j)==0 then true else
    (((w>>>j)%2==0)||test j) && branches w test n (j+1)
def walk (p tab : Nat) (exc : List (Nat×Nat)) : List (Nat×List Nat) → Nat → Bool
 | [],q=>exc.any fun (v,w)=>v==q && hit p q w
 | (x,rs)::ss,q=>
   let mask:=opts q tab rs 65535
   branches mask (fun v=>walk p tab exc ss (q ||| (v<<<(4*x)))) 16 0
def check (p k t c tab : Nat) (exc : List (Nat×Nat)) :=
 validK p k && ts p==t && cs p k==c && tables t c==tab && walk p tab exc stages 0
#print axioms geometry
#print axioms check
end PencilFour
'''
(p/'PencilFour.lean').write_text(head)
def apply(m,x):
    return (m&15 if x&1 else 0)^(m>>4&15 if x&2 else 0)^(m>>8&15 if x&4 else 0)^(m>>12&15 if x&8 else 0)
def encode(idx):
    b=ps[idx]
    B=[[0]*16 for i in range(16)]
    for x in range(16):
        row=0
        for j in range(4):
            if x>>j&1:row^=b>>(16*j)&65535
        B[x]=[apply(row,y) for y in range(16)]
    k=[1]+[next(x for x in range(1,16) if B[x][a]==0) for a in range(1,16)]
    t=[B[a][a] for a in range(16)];c=[B[a][k[a]] for a in range(16)]
    pack=lambda v:sum(x<<(4*i) for i,x in enumerate(v))
    sections=[]
    for a,u,z in planes:
        e=t[a]^t[u]^t[z];bad={0,c[a],c[u],c[z],e,e^t[a],e^t[u],e^t[z]}
        sh=[sum(1<<(y^h) for y in range(16) if y not in bad) for h in range(16)]
        sections.append(sum(mask<<(16*j) for j,mask in enumerate(sh)))
    tab=sum(s<<(256*j) for j,s in enumerate(sections))
    ex='['+','.join(f'({q},{w})' for q,w in extras[idx])+']'
    return f'theorem noOffset{idx} : PencilFour.check {b} {pack(k)} {pack(t)} {pack(c)} {hex(tab)} {ex} = true := by decide +kernel\n#print axioms noOffset{idx}\n'
common='import PencilFour\nnamespace RoundSixOffsets\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
for start in range(0,len(ps),24):
    (dest/f'Offsets{start}.lean').write_text(common+''.join(encode(i) for i in range(start,min(start+24,len(ps))))+'end RoundSixOffsets\n')
