import Init
namespace CubicKernel
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def xs := List.range 256
def pick (tab i : Nat) := (tab >>> (8*i)) % 256
def bit (z i : Nat) := (z >>> i)%2
def bx : Nat → Nat → Nat → Nat
 | 0,_,_ => 0
 | k+1,a,b => (a%2+b%2)%2 + 2*bx k (a/2) (b/2)
def nib := 0x102030405060708090a0b0c0d0e0f010003020504070609080b0a0d0c0f0e02030001060704050a0b08090e0f0c0d03020100070605040b0a09080f0e0d0c04050607000102030c0d0e0f08090a0b05040706010003020d0c0f0e09080b0a06070405020300010e0f0c0d0a0b080907060504030201000f0e0d0c0b0a090808090a0b0c0d0e0f000102030405060709080b0a0d0c0f0e01000302050407060a0b08090e0f0c0d02030001060704050b0a09080f0e0d0c03020100070605040c0d0e0f08090a0b04050607000102030d0c0f0e09080b0a05040706010003020e0f0c0d0a0b080906070405020300010f0e0d0c0b0a09080706050403020100
def ep := 0xf652c7b46c241cfda297847cdd4b39170df2a794858a8f8c8d7b29ee5a36120ef351c6423ee3a891868b79de4acf45ca46cbb099772d1b0907f4a563211ffc54c543c8b16f25eaaf6523e858c1b69b80898e7adfbc9d827e2aefac64d5ba9f75dabf9c742ced5bc040c9473de25ec3413f15fa5632e75dc2b76dd24e3a16fba06020e9ae93712fecad92877d2b19fea361d6bb69271d0bf0503010f957c4b59a76db49ceb398817fdcbd6bd0b99e838878281808f1a662d74d3be0a967d44ccdb26ed3b868d14fcc443c140c04f55331e6ab9070d9be6a26eb5937e45c34e5aa66221e0a0602f7a49573d84838e15f3513f8a196722e1aff5533110f050301
def lg := 0x770f7c0808c630d18fe31c5deed4a67a5e3997726b87cb4892e2023d9921144abd3f2565d9e2a14476da2413c843953d15b3f37cdcf95bcfcdcbe619087b2979d2955aa6ca1523b86b160fb5a3ebbccb77b76a42d1f43d8ec49c4176ff60c7fa051a99cb05fcb59f50b16eb7a75d72ce8ade6e7d5e9ae4f74d6eaf450a858af57a773f3e5acd44eca5e9f9b150a792bba3d85fa54286b3a421eb6a3c3486e7e1091882298e225b3628b06bf30fddd6638834640f1d25c1394ced036bddb8f968eda93354582f01224e10f21058a2f657809c99a72a6e44d6a27b9f9b51dc27dc11c69f8c808714cef818d340ee0046403dfee33681bc74bc61a023201190000
def xorB (a b : Nat) := pick nib (16*(a%16)+b%16) + 16*pick nib (16*(a/16)+b/16)
def xt (a : Nat) := if a<128 then 2*a else xorB (2*a%256) 27
def times (k a b : Nat) : Nat := match k with
 | 0 => 0
 | k+1 => xorB (if b%2==1 then a else 0) (times k (xt a) (b/2))
def mult (a b : Nat) := if a==0 || b==0 then 0 else pick ep ((pick lg a + pick lg b)%255)
def powF (a e : Nat) := if a==0 then 0 else pick ep ((pick lg a * e)%255)
theorem fieldTables :
  ((List.range 16).all fun a => (List.range 16).all fun b => pick nib (16*a+b)==bx 4 a b) &&
  ((List.range 255).all fun i =>
    pick ep i != 0 && pick lg (pick ep i)==i && pick ep ((i+1)%255)==times 8 (pick ep i) 3) &&
  (pick ep 0==1) = true := by decide +kernel
def dot (k z m : Nat) : Nat := match k with
 | 0 => 0
 | k+1 => ((z%2)*(m%2)+dot k (z/2) (m/2))%2
def sec (f : Nat → Nat) (a b x : Nat) :=
  xorB (xorB (f x) (f (xorB x a))) (xorB (f (xorB x b)) (f (xorB (xorB x a) b)))
def lut := 0xd16cc27a639e2a347965c36d62de46aef10b005c857b19a762cd8836f2b9b10d7355af738fb3230314757e52d44f0a3a15d0ee7236ad8aae4c3ab32b1ed662a2fe58bcbd786ba0f22361d1834d5ae10069d51ea655188f201eb26b74873a9b734a3388a93caa4e66fb809602f084e994eb2cd9e53e528bfaf5c4daa7106a7cac8910c20eae68c2b7d9f216dfd347ff6f9f09c1a168e526bb1fcf77e688a334b8233451ec8391fca265268cd27ddb5d007cc0de6b15e88d9feff364c673ce06e3b7c0bb3b895462aeae2e3ffffc364e223613f889a46fbac36e488f4addf5280525985fea226f95368925716277cb86639dd6e0002fd0a81a75db388a73890000
theorem cubicTable : (xs.all fun x => pick lut x == xorB (powF x 21)
  (xorB (mult 163 (powF x 76)) (mult 162 (powF x 196)))) = true := by decide +kernel
def exps : List Nat := [6,36,66,96,136]
structure W where
  a : Nat
  b : Nat
  n : Nat
  m : Nat
  f : Nat
  g : Nat
def cert : List W := [⟨1,4,126,160,18800518620,1480499941449⟩,
  ⟨1,10,126,160,1378823484917,1907663099241⟩,
  ⟨1,16,126,160,1893167058312,1811825852517⟩,
  ⟨1,28,126,160,1895963128880,1805976675777⟩,
  ⟨1,30,126,160,1089333976481,1379825616197⟩,
  ⟨1,40,126,160,128152145711,1897512079828⟩,
  ⟨1,48,126,160,1790042627779,1395943924828⟩,
  ⟨1,50,126,160,979650148178,1787715175640⟩,
  ⟨1,54,126,160,964072034959,1067442803856⟩,
  ⟨1,68,126,160,1908339970221,1088598624309⟩,
  ⟨1,74,126,160,1070407123076,111278050581⟩,
  ⟨1,82,126,160,1392266760552,984093112477⟩,
  ⟨1,128,126,160,1793209637767,1399628300472⟩,
  ⟨1,130,126,160,984939475478,1790343127100⟩,
  ⟨1,138,126,160,964418809459,1072832566736⟩,
  ⟨1,148,126,160,125267768275,1892164423828⟩,
  ⟨1,160,126,160,1896442595532,1809218823297⟩]
def actual (w : W) := (xs.map (sec (pick lut) w.a w.b)).eraseDups
def normals (w : W) := let values := actual w
  let c := sec (pick lut) w.a w.b 0
  w.a != 0 && w.b != 0 && w.a != w.b && w.n != 0 && w.m != 0 && w.n != w.m &&
  values.length == 64 && (values.all fun v => dot 8 (xorB v c) w.n == 0 && dot 8 (xorB v c) w.m == 0)
def affineForm (w : W) (n f : Nat) := let c := sec (pick lut) w.a w.b 0
  bit f 0 == 1-dot 8 c n && ((List.range 40).all fun i =>
    let d := pick 0x8860422406 (i/8)
    let k := sec (fun t => powF t d) w.a w.b 0
    bit f (1+i) == dot 8 (mult (2^(i%8)) k) n) && f < 2^41
theorem planeData : (cert.all fun w => normals w && affineForm w w.n w.f && affineForm w w.m w.g) = true := by decide +kernel
/- Probe index 0 represents the empty set. Equal nonzero indices cancel (two toggles). -/
def formAt (f i j : Nat) := (bit f 0 + (if i==0 then 0 else bit f i) + (if j==0 then 0 else bit f j))%2
def oddAt (i j : Nat) :=
  ((cert.foldl (fun t w => t + formAt w.f i j * formAt w.g i j) 0)%2)==1
theorem quadraticIdentity : ((List.range 41).all fun j => (List.range (j+1)).all fun i => oddAt i j) = true := by decide +kernel
def weight (d : Nat) := ((List.range 8).filter fun i => bit d i == 1).length
theorem allowedExponents : (((List.range 255).filter fun d => d%5==1 && weight d<=3) ==
  [1,6,11,16,21,26,36,41,56,66,76,81,96,131,136,146,161,176,196]) = true := by decide +kernel
theorem rayPowers : (([0,1,2,3,8,9,10,11] : List Nat).map (fun i => (1+2*i)%17)) =
    [1,3,5,7,0,2,4,6] := by decide +kernel
theorem sectorCounts : (70161*61200 + 4369*255 + 1 = 2^32) ∧
    ((2^32 : Nat)*256^7=2^88) ∧ ((12*255 + 66*255^2 : Nat) = 4294710) := by decide +kernel
#print axioms fieldTables
#print axioms cubicTable
#print axioms planeData
#print axioms quadraticIdentity
#print axioms allowedExponents
#print axioms rayPowers
#print axioms sectorCounts
end CubicKernel
