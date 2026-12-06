import Init
namespace CompactXor
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Binary polynomial multiplication in the AES polynomial basis. -/
def mulSteps : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | k+1,x,y => (if y%2==1 then x else 0) ^^^
      mulSteps k (if x≥128 then (2*x)%256 ^^^ 27 else 2*x) (y/2)
def mul (x y : Nat) := mulSteps 8 x y
def gen (n : Nat) (f : Nat → Nat) : ByteArray := Id.run do
  let mut a := ByteArray.emptyWithCapacity n
  for i in [:n] do a:=a.push (f i).toUInt8
  return a
@[inline] def byteAt (a : ByteArray) (i : Nat) : Nat := (a.get! i).toNat
def multTable := gen 65536 fun i => mul (i/256) (i%256)
@[inline] def prod (x y : Nat) := byteAt multTable (256*x+y)
def powers : Array ByteArray := Id.run do
  let mut out:=#[gen 256 (fun _=>1)]
  for _ in [:255] do
    let prev:=out.back!
    out:=out.push (gen 256 fun x => prod x (byteAt prev x))
  return out
@[inline] def powF (e x : Nat) := byteAt powers[e]! x
def fieldK := ((List.range 256).filter fun x => powF 16 x==x).toArray
def decode (i : Nat) := (fieldK[i%16]!) ^^^ prod 2 (fieldK[i/16]!)
def tr (x : Nat) := x ^^^ powF 16 x
def sector (e row : Nat) := gen 65536 fun i =>
  let v:=tr (prod (decode (i/256)) (powF e (i%256)))
  if row==0 then v else prod 2 v
def secP := sector 21 0
def secQ := sector 76 0
def secR := sector 21 1
def secT := sector 76 1
def makeH (cs : List Nat) := gen 256 fun x =>
  (([11,26,41,56,131,146,161,176] : List Nat).zip cs).foldl
    (fun s u=>s ^^^ prod u.2 (powF u.1 x)) 0
def makeLut (h : ByteArray) (z : Nat) := Id.run do
  let p:=256*(z%256)
  let q:=256*((z >>> 8)%256)
  let r:=256*((z >>> 16)%256)
  let t:=256*((z >>> 24)%256)
  let mut v:=ByteArray.emptyWithCapacity 256
  for x in [:256] do
    v:=v.push ((byteAt h x ^^^ byteAt secP (p+x) ^^^ byteAt secQ (q+x) ^^^
                 byteAt secR (r+x) ^^^ byteAt secT (t+x)).toUInt8)
  return v
def parity8 (x : Nat) := let y:=x ^^^ (x >>> 4); let z:=y ^^^ (y >>> 2); (z ^^^ (z >>> 1))%2
def orth : Array Nat := (List.range 256 |>.map fun x =>
    (List.range 256).foldl (fun t n => if parity8 (n &&& x)==0 then t + (1 <<< n) else t) 0).toArray
def probes (a b : Nat) : Array Nat := Id.run do
  let r := ([6,36,66,96,136] : List Nat).flatMap fun e =>
    let k:=powF e a ^^^ powF e b ^^^ powF e (a^^^b)
    (List.range 8).map fun j=>prod k (1<<<j)
  let arr:=r.toArray
  let mut probes:=#[0]++arr
  for i in [:40] do
    for j in [i+1:40] do probes:=probes.push (arr[i]! ^^^ arr[j]!)
  let mut basis:=#[]
  for bit in [:8] do
    let mut w:=0
    for j in [:821] do
      if (probes[j]! >>> bit)%2==1 then w:=w + (1 <<< j)
    basis:=basis.push w
  let mut masks:=#[0]
  for bit in [:8] do
    let n:=masks.size
    for j in [:n] do masks:=masks.push (masks[j]! ^^^ basis[bit]!)
  return masks
structure Plane where
 a : Nat
 b : Nat
 c : Nat
 offsets : ByteArray
 tests : Array Nat
 deriving Inhabited
def newPlane (code : Nat) : Plane := Id.run do
  let a:=code/256
  let b:=code%256
  let c:=a^^^b
  let mut span:=#[0,a,b,c]
  let mut offsets:=ByteArray.emptyWithCapacity 24
  for i in [:8] do
    let v:=1 <<< i
    if !span.contains v then
      let n:=span.size
      for j in [:n] do span:=span.push (span[j]! ^^^ v)
      for t in [v,v^^^a,v^^^b,v^^^c] do offsets:=offsets.push t.toUInt8
  return ⟨a,b,c,offsets,probes a b⟩
def ones := (1 <<< 821)-1
@[inline] def coset (lut o : ByteArray) (i : Nat) :=
  byteAt lut (byteAt o i) ^^^ byteAt lut (byteAt o (i+1)) ^^^
  byteAt lut (byteAt o (i+2)) ^^^ byteAt lut (byteAt o (i+3))
/-- The extra bit signals a malformed plane or a second derivative of rank other than six. -/
def indicator (lut : ByteArray) (w : Plane) : Nat := Id.run do
  if w.a==0 || w.b==0 || w.a==w.b || w.offsets.size != 24 then return 1 <<< 821
  let c:=byteAt lut 0 ^^^ byteAt lut w.a ^^^ byteAt lut w.b ^^^ byteAt lut w.c
  let mut mask:=(1 <<< 256)-1
  for j in [:6] do mask:=mask &&& orth[(c ^^^ coset lut w.offsets (4*j))]!
  let n:=mask.log2
  let mask':=mask-(1 <<< n)
  let m:=mask'.log2
  if m==0 || mask'-(1 <<< m) != (1 <<< (m^^^n))+1 then return 1 <<< 821
  let p:=w.tests[n]!
  let q:=w.tests[m]!
  return (if parity8 (n &&& c)==0 then ones^^^p else p) &&&
         (if parity8 (m &&& c)==0 then ones^^^q else q)
def checkPlanes (ps : Array Plane) (lut : ByteArray) (bits : Nat) : Bool := Id.run do
  let mut w := bits
  let mut out := 0
  for _ in [:bits.log2+1] do
    if w==0 then break
    let k := w.log2
    if k≥ps.size then return false
    let truth:=indicator lut (ps[k]!)
    if truth>ones then return false
    out:=out^^^truth
    w:=w-(1<<<k)
  return out==ones
end CompactXor
