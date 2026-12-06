import BoundaryReflection
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem compactFirst : (boundary_certificate% 127 65536 0xc122140) = true := by decide +kernel
#print axioms compactFirst
theorem onePlaneRemoved : (boundary_certificate% 127 65536 0xc122100) = false := by decide +kernel
#print axioms onePlaneRemoved
