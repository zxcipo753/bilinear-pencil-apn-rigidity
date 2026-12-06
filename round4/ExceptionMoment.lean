import CubicKernel
open CubicKernel
namespace Exceptional
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def ex : List Nat := [21,6,36,66,96,136,1,16]
def triples := ex.flatMap fun i => ex.flatMap fun j =>
  ex.filterMap fun k => if (i + 8*j + 16*k)%255 == 0 then some (i,j,k) else none
theorem powerSum25 : triples = [(21,21,36),(6,21,21)] := by decide +kernel
def scales := (List.range 255).map fun j => pick ep ((115*j)%255)
def reps : List Nat := [1,3,5,15,17]
theorem scaleCoverage :
 (scales.eraseDups.length == 51 &&
 (((List.range 256).drop 1).all fun e =>
   (reps.filter fun r => scales.any fun s => mult r s == e).length == 1)) = true := by decide +kernel
theorem conjugatePowers : (xs.all fun t =>
 (powF (powF t 21) 16 == powF t 81) &&
 (powF (powF t 76) 16 == powF t 196) &&
 (powF (powF t 16) 16 == t)) = true := by decide +kernel
#print axioms powerSum25
#print axioms scaleCoverage
#print axioms conjugatePowers
end Exceptional
