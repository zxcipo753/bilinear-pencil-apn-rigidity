import CompactData
open CompactXor
def getWord (b : ByteArray) (i n : Nat) : Nat := Id.run do
 let mut r:=0
 for j in [:n] do r:=r*256 + byteAt b (i+n-1-j)
 return r
def runOne (base : System.FilePath) (sh : Nat) (lo hi : Nat) (limit : Nat) (h : ByteArray) (reps : ByteArray) : IO Nat := do
 let path:=base / "certificates" / s!"{sh}-{lo}-{hi}.bits"
 let bytes←IO.FS.readBinFile path
 let mut atPos:=0
 let mut n:=0
 for i in [lo:min hi (lo+limit)] do
   let sz:=getWord bytes atPos 2
   if sz==0 || atPos+2+sz>bytes.size then throw (IO.userError "corrupt size")
   let b:=getWord bytes (atPos+2) sz
   let z:=getWord reps (4*i) 4
   if !verify h z b then throw (IO.userError s!"false certificate {sh} {i}")
   atPos:=atPos+2+sz
   n:=n+1
 if limit≥hi-lo && atPos != bytes.size then throw (IO.userError "extra or short data")
 return n
def main (args : List String) : IO UInt32 := do
 let [base,pindex,workers,maxRows]:=args | throw (IO.userError "usage: directory worker  num-workers limit-per-worker (0 for all)")
 let id:=pindex.toNat!
 let jobs:=workers.toNat!
 let maxN:=maxRows.toNat!
 let mut cnt:=0
 let mut shard:=0
 for (s,h) in [(63,CompactXor.makeH [73, 176, 244, 0, 221, 89, 185, 49]),(95,CompactXor.makeH [223, 237, 111, 0, 82, 80, 80, 14]),(123,CompactXor.makeH [91, 237, 231, 0, 251, 205, 124, 26]),(399,CompactXor.makeH [124, 0, 205, 0, 124, 162, 163, 205])] do
   let reps←IO.FS.readBinFile (System.FilePath.mk base / s!"orbits-{s}.bin")
   let n:=reps.size/4
   for j in [:(n+8191)/8192] do
     if shard%jobs==id then
       let lo:=8192*j
       let hi:=min n (lo+8192)
       let limit:=if maxN==0 then hi-lo else maxN-cnt
       let checked←runOne base s lo hi limit h reps
       cnt:=cnt+checked
       IO.println s!"{s} {lo} {lo+checked} {checked} {cnt}"
       (←IO.getStdout).flush
       if maxN>0 && cnt≥maxN then return 0
     shard:=shard+1
 return 0
