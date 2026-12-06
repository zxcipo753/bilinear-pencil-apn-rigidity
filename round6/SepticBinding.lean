import ScalarCorpus
import SepticException
namespace SepticBinding
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem rootsAndImage : (Septic.roots 16362805502098057663 16610 && ScalarCorpus.isScalar 16362805502098057663 &&
 ((List.range 17).filter (fun i=>CubicKernel.bit 16610 i==1)).length==5)=true := by decide +kernel
theorem cubicCoefficients : ((Septic.exps.zip (ScalarCorpus.hc 16362805502098057663) ++ (BoundaryKernel.termsOf 127 9502720).drop 8).filter (fun t=>t.2 != 0))=SepticBranch.termList := by decide +kernel
#print axioms rootsAndImage
#print axioms cubicCoefficients
end SepticBinding
