import Init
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
def planes : List Nat := [801, 1345, 1889, 2433, 2977, 3521, 4065, 1602, 1874, 2690, 2962, 3778, 4050, 1859, 1619, 2947, 2707, 4035, 3795, 3204, 3476, 3748, 4020, 3461, 3221, 4005, 3765, 3718, 3990, 3238, 3510, 3975, 3735, 3495, 3255]
def stages : List (Nat × List Nat) := [(3,[18]),(5,[4116, 8771]),(6,[28708, 57397, 53541, 33091]),(7,[8214, 32805, 53315, 57636, 28981, 4662, 1110]),(9,[12312, 17027, 21637, 26727]),(10,[36904, 65593, 61737, 41347, 46214, 74873, 51287, 71017]),(12,[77896, 98393, 118890, 94537, 82309, 123258, 111178, 86662, 107129, 92215, 115546, 103273]),(11,[16410, 41001, 61571, 139388, 65832, 37177, 135532, 12858, 131676, 70791, 128060, 25690, 50281, 75862, 2202, 46457, 22138]),(13,[20508, 81993, 94341, 122987, 135290, 98632, 78169, 139626, 119163, 115275, 103047, 25148, 127578, 90729, 132154, 13404, 108598, 6300, 111451, 86905, 18044, 10955]),(14,[45100, 86090, 110726, 73789, 106587, 131193, 69933, 102731, 115079, 49468, 90458, 127337, 119368, 139865, 78442, 98939, 136249, 37996, 66685, 124981, 30892, 59581, 95083, 82810, 62829, 42364, 55725, 35275]),(15,[24606, 49197, 90187, 127111, 69692, 102490, 114793, 74028, 106826, 131462, 45373, 86363, 110969, 123465, 135813, 21054, 82539, 94842, 140419, 17502, 42093, 62588, 10398, 34989, 55499, 119641, 99178, 78715, 66924, 38269, 13950, 59820, 31165, 6846, 3294])]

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
