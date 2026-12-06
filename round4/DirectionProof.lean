import CubicKernel
namespace DirectionProof
open CubicKernel
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def dual := 0xdfde5f5e9f9e1f1efffe7f7ebfbe3f3ecfce4f4e8f8e0f0eefee6f6eafae2f2e5756d7d6171697967776f7f63736b7b64746c7c6070687866766e7e62726a7a61b1a9b9a5b5adbda3b3abbba7b7afbfa0b0a8b8a4b4acbca2b2aabaa6b6aebea93921312d3d25352b3b23332f3f2737283820302c3c24342a3a22322e3e26362bdbc3d3cfdfc7d7c9d9c1d1cdddc5d5cadac2d2cedec6d6c8d8c0d0ccdcc4d4c3534b5b47574f5f4151495945554d5d42524a5a46564e5e4050485844544c5c47978f9f83938b9b85958d9d8191899986968e9e82928a9a84948c9c809088988f1f07170b1b03130d1d0515091901110e1e06160a1a02120c1c0414081800100
def invDual := 0xf7f67b7ab1b03d3cd5d4595893921f1ee7e66b6aa1a02d2cc5c4494883820f0efffe7372b9b83534dddc51509b9a1716efee6362a9a82524cdcc41408b8a0706f3f27f7eb5b43938d1d05d5c97961b1ae3e26f6ea5a42928c1c04d4c87860b0afbfa7776bdbc3130d9d855549f9e1312ebea6766adac2120c9c845448f8e0302f5f47978b3b23f3ed7d65b5a91901d1ce5e46968a3a22f2ec7c64b4a81800d0cfdfc7170bbba3736dfde535299981514edec6160abaa2726cfce434289880504f1f07d7cb7b63b3ad3d25f5e95941918e1e06d6ca7a62b2ac3c24f4e85840908f9f87574bfbe3332dbda57569d9c1110e9e86564afae2322cbca47468d8c0100
theorem dualBasis :
  (xs.all fun t => pick invDual (pick dual t) == t &&
    ((List.range 8).all fun j => bit (pick dual t) j == (mult t (2^j))%2)) = true := by decide +kernel
def projection (n k : Nat) := pick dual (mult (pick invDual n) k)
def parity (n k : Nat) := projection n k % 2
def insert : Nat → Nat → Nat → Nat
 | 0, _, base => base
 | h+1, v, base =>
   if bit v h==0 then insert h v base else
   let p := pick base h
   if p==0 then base + (v <<< (8*h)) else insert h (xorB v p) base
def coeffs (vals : List Nat) (a b : Nat) := vals.map fun lut =>
  xorB (pick lut a) (xorB (pick lut b) (pick lut (xorB a b)))
def lowForm (n c : Nat) (ks : List Nat) :=
  (1 - parity n c) + 2*ks.foldr (fun k tail => projection n k + 256*tail) 0
def quadTables : List Nat := [0xd9d5cad20f086b78c32426d5d13d43bb367fedb0296b85d3d173fc4a0aa350ed55a2b65553afc72fdfc3cac21d0a7f7c8537ae084af316bbf2ab2f62f9ab5315b6a20101322df2f926d9678c669250b078290742356f3d7315af9c329c2d62c7638c24df37d307f76367d2c2f3fc352e92381da30faef7426f2e1643367c3866a1f2e8aff9a1c78bfc4443ef60d3a80fb5a334362439d2db15e8628b40b640a2b51d0cb03d9ef344783b3760347c0c509e73ef16df39d92baea8293b2b26dbc27f3492cd7535efbba808b30766cd0ab54a446f75898cdbca6085b3426789c33932822f8be853822d752e9ed16b3bf7b338cded0c2bd58963829ca1ab55400100,0xc7caf30a3863248bf94285ca7f922b3208a1edb0db24161d7f60d239d59c50ed372dd9373478f24a55f9f3ab2fd5a1af16a8296339d12e323d354ab66b35349ed92d0101cd6f3d6b85c715a3e8fc50b08bdb8226b3b592609e78dfcddf6fb6f240a34255a81d82c340150aabd1d2b344fcbb2f9c3829c326b5442e2b08afbbe8623dd3786b62f20fd23b2b36a21d7338679c070842ef0a539ed3b60fc2d9c22d672f0cb0928cd13b8b75a8a207af0c508c60362e55efc7892973db75898553aba107fcae43b3363273636682e8aed567393bb543f7a353f3a216662615f7f9efcd7c4a0fd3347c6f43448c7f2475c366bbaeed0c89caf7407cdf623537c20100,0xcac7f2b634d375db444389c7927f2682e8fcedb08b75f740928c6235d92d50ed679cd5673829f3abb544f24ac2d9fcaef71578d3353dc382d139ab0a3b393873d59c01017cdfd13b89caa8a208a150b0db8b322bef557f8c73296f7c6fdf0af31da243b51540322e1da8b64a3d62eff9a107c22d34782e2b55f9c326e8ae0708d2d163293bd2f353626b2666a3409e34372dbbe843b3b60f73630a532fd52f9c37c20cb07f603d6bdb2415a3bbae0c50608c66c3b5b3ca85789e8b2485890f4afcbba1af42ef66829ed3363208afd937356b554216a20ff2a3f7362ba81644b37ccdab536338cddf42f9609275242e3607afed0c85c7161dcd6fd239672f0100,0xd5d9c76253e83b292e752bd93dd142076692edb0783b89633d9ea1abb6a250edb5a30ab50faecac26f2ec72f40b692cd8967afe8abf2f707f34ac2d2444a0fa80aa30101829cf3442bd53760367f50b02978bb4339dfd19ea8ae2d822d9cd2cad360756f6763bb16d337622ff2a139c37f3440a253af1643dfc3f74266cd3436fcf308ae44fccadba1f942b38c63155355a238667535628ba808d2db1d0a1da355400cb0d173f2f9296b678c38cd0c50739eb3f76f35d526af15786b262b8b2f92387f7c2439b30715e8efbb367cb655abf9df2485608bc78c89ef4337852e358232c2db080f329c24c3733d3b6b16ef347ced0c26d985d3322dfc4ab51d0100,0xb1b1b150e0bcb00db0ec5ce15050ec0d01e1edece05c5c01e15de1bcb151e1e00c5de151ede050bc515c50bc015050e0ec5dedbdbd50ece050bdbdb1b0010d5db151bdbced51b1ecec500c5101e1b1b0eded0dec015db10c510d5de00c0c50b1bd0c5c0c51bce0ecbc51b1bde150bcecb1e0bc0cede0b05c515cb05cbced0dbd50e1bded5cb1e1edb15cb0bc0cbd5d0d0c5d0dbdb0bde10d0c01e10d0150bc0c5dbd5d5ce15db1ece05c0c51ed0d51505151bd5c5d01e15c0d510db0b0b0e001b1e050e0b0bd01ed0c0101edbcede15101b00c5cb05dede15db0bcb05dececbc0d0d01e0bce0e05decb00cb1ecec5cbded0d0d0cec505c01ed51e1bc5dbd0100]
theorem lowerTables : (xs.all fun x =>
  quadTables.map (fun t => pick t x) == ([6,36,66,96,136] : List Nat).map (fun e => powF x e)) = true := by decide +kernel
def dataOK (lut w : Nat) :=
  let a := pick w 0
  let b := pick w 1
  let n := pick w 2
  let m := pick w 3
  let f := (w >>> 32)%2^41
  let g := w >>> 73
  let c := sec (pick lut) a b 0
  let cols := ([1,2,4,8,16,32,64,128] : List Nat).map fun h => xorB c (sec (pick lut) a b h)
  let basis := cols.foldl (fun acc v => insert 8 v acc) 0
  let ks := coeffs quadTables a b
  a != 0 && b != 0 && a != b && n != 0 && m != 0 && n != m &&
  ((List.range 8).filter fun i => pick basis i != 0).length == 6 &&
  (cols.all fun z => parity n z == 0 && parity m z == 0) &&
  f == lowForm n c ks && g == lowForm m c ks
def spread (stride : Nat) : Nat → Nat → Nat
 | 0, _ => 0
 | k+1, n => n%2 + ((spread stride k (n/2)) <<< stride)
def gramProduct (w : Nat) := spread 10 41 ((w >>> 32)%2^41) * spread 410 41 (w >>> 73)
def G (s i j : Nat) := (s >>> (10*(i+41*j)))%2
def gramOK (rows : List Nat) :=
 let s := rows.foldl (fun a w => a + gramProduct w) 0
 rows.length < 1024 && G s 0 0 == 1 && ((List.range 40).all fun k =>
    let i:=k+1
    (G s i 0 + G s 0 i + G s i i)%2 == 0 &&
    ((List.range k).all fun t => G s i (t+1) == G s (t+1) i))
def verify (lut : Nat) (terms : List (Nat × Nat)) (rows : List Nat) :=
  (xs.all fun x => pick lut x == terms.foldl (fun t term => xorB t (mult term.2 (powF x term.1))) 0) &&
  (rows.all (dataOK lut)) && gramOK rows
#print axioms dualBasis
#print axioms lowerTables
end DirectionProof
