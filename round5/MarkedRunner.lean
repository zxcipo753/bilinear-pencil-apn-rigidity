import CompactData
open CompactXor
def word (x : ByteArray) (i n : Nat) : Nat := Id.run do
 let mut z:=0
 for k in [:n] do z:=z*256+byteAt x (i+n-k-1)
 return z
def main : IO Unit := do
 let root:=System.FilePath.mk "marked_six"
 for (id,coeffs) in ([(2016,[185, 77, 235, 188, 188, 87, 16, 89]),(2018,[62, 126, 173, 19, 18, 240, 147, 142]),(2020,[170, 151, 224, 34, 207, 224, 154, 75]),(3040,[136, 168, 29, 206, 35, 64, 21, 132]),(3936,[55, 241, 119, 78, 79, 122, 172, 103]),(3937,[86, 74, 2, 236, 236, 94, 171, 234]),(12768,[124, 43, 39, 111, 223, 42, 38, 205]),(12770,[124, 139, 211, 102, 54, 99, 219, 205])] : List (Nat×List Nat)) do
   let h:=makeH coeffs
   let codes←IO.FS.readBinFile (root / s!"orbits-{id}.bin")
   let raw←IO.FS.readBinFile (root / "certificates" / s!"{id}-0-4369.bits")
   let mut offset:=0
   let mut checked:=0
   for j in [:4369] do
     let n:=word raw offset 2
     let z:=word codes (4*j) 4
     if n==0 then
       if id != 12770 || j != 10 || z != 9502720 then throw (IO.userError "unexpected exception")
     else
       if offset+2+n>raw.size || !verify h z (word raw (offset+2) n) then throw (IO.userError "false XOR")
       checked:=checked+1
     offset:=offset+2+n
   if offset != raw.size then throw (IO.userError "extra data")
   IO.println s!"{id} {checked}"
