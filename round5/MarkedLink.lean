import MarkedSix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exceptionalRepresentative :
 (MarkedSix.terms 12770 9502720 ==
 [(11,124),(26,139),(41,211),(56,102),(131,54),(146,99),(161,219),(176,205),
  (21,240),(81,82),(76,0),(196,0)])=true := by decide +kernel
#print axioms exceptionalRepresentative
