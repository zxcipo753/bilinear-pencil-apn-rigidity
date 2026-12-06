import DirectionProof
open CubicKernel DirectionProof
namespace SepticBranch
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def cube := 0x4070b8406110c1877ac3cd91bad900791f002e3f52c1c6a4bad5f4b8d4ac6ace61f9776152717725a7c7b87b7939001c7a00cefcb8b4c2791863958bf563e3ef26a91e1f007c1815904d8cf253e63ad337e3db47e802d984e29d1a001ac06a2a5343c31b0019dbf55f6cad7be54409b256d079f16123f84b025e7f001e1d805f91183e2df820269ba8ba00a57da5f161a2fda0a3c3004d2d0f323a76102afc48a279888fd9a9e9ba6b5a00c0a0a1848b4888a47ea600adee2efdb357b29c9d7b00a00a761a591979ac4ccadb0e9634a2b8ba021a3f1371b87cc79a16818fc60000c5c9966fb3c47d1aeef9bac1b7152b319b23d55e20d30e781a7063614ca300
def lookupNat : List Nat → Nat → Nat
 | [],_ => 0 | v::_,0 => v | _::xs,n+1 => lookupNat xs n
def lit (v i j k : Nat) := bit v i * bit v j * bit v k
def moment (sel i j k : Nat) := (xs.foldl (fun s x=>
 let t:=sel-1
 let val:=if sel==0 then pick cube x else
   xorB (pick cube x) (mult (2^(t%8)) (pick (lookupNat quadTables (t/8)) x))
 s+lit val i j k) 0)%2
def form (i j k : Nat) :=
 let c:=moment 0 i j k
 c + (List.range 40).foldl (fun s r=>s + (((moment (r+1) i j k+c)%2) <<< (r+1))) 0
def termList : List (Nat×Nat) := [(11,191),(26,169),(41,92),(56,9),(131,233),(146,92),(161,20),(176,227),(21,240),(81,82)]
theorem polynomial : (xs.all fun x=>pick cube x == termList.foldl (fun v t=>xorB v (mult t.2 (powF x t.1))) 0)=true := by decide +kernel
#print axioms polynomial
theorem moment0 : form 0 1 2=4154421870 := by decide +kernel
#print axioms moment0
theorem moment1 : form 0 1 3=6932391676 := by decide +kernel
#print axioms moment1
theorem moment2 : form 0 1 4=5929446788 := by decide +kernel
#print axioms moment2
theorem moment3 : form 0 1 5=3025553992 := by decide +kernel
#print axioms moment3
theorem moment4 : form 0 1 6=4695669958 := by decide +kernel
#print axioms moment4
theorem moment5 : form 0 1 7=6500134852 := by decide +kernel
#print axioms moment5
theorem moment6 : form 0 2 3=4548781212 := by decide +kernel
#print axioms moment6
theorem moment10 : form 0 2 7=5459471644 := by decide +kernel
#print axioms moment10
def allowedMoments : List Nat := [3025553992, 4154421870, 4548781212, 4695669958, 5459471644, 5929446788, 6500134852, 6932391676]
def allowedRow (key w : Nat) :=
 let l:=(w>>>32)%2^41;let r:=w>>>73
 ((allowedMoments.contains l || (List.range 6).any (fun j=>l == (1<<<(j+1))+(key>>>j)%2)) &&
 (List.range 41).any (fun j=>r==1<<<j))
def valid (key : Nat) (ds extra : List Nat) := key<64 && ds.all (dataOK cube) && extra.all (allowedRow key) && gramOK (ds++extra)
theorem sixBitCover (z : Nat) : z%64<64 ∧ ∀ j : Fin 6, ((z%64)>>>j.val)%2=(z>>>j.val)%2 := by
 constructor
 · exact Nat.mod_lt _ (by decide)
 · intro j
   have cases : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 ∨ j.val=4 ∨ j.val=5 := by omega
   rcases cases with h|h|h|h|h|h <;> simp [h,Nat.shiftRight_eq_div_pow] <;> omega
#print axioms sixBitCover
end SepticBranch
