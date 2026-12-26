import Conjectures.TriangleLogSaving.Ol02.Quotient

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx7p0 : ((atClass (others allpacks) 7).take 248).all (inspectMiddle 7) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx7p1 : (((atClass (others allpacks) 7).drop 248).take 248).all (inspectMiddle 7) = true := by decide +kernel

end Trip

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx7p2 : (((atClass (others allpacks) 7).drop 248).drop 248).all (inspectMiddle 7) = true := by decide +kernel

end Trip
