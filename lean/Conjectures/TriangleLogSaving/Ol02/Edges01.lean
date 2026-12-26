import Conjectures.TriangleLogSaving.Ol02.Quotient

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx0p2 : ((((atClass (others allpacks) 0).drop 248).drop 248).take 248).all (inspectMiddle 0) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx0p3 : ((((atClass (others allpacks) 0).drop 248).drop 248).drop 248).all (inspectMiddle 0) = true := by decide +kernel

end Trip

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx5p0 : (atClass (others allpacks) 5).all (inspectMiddle 5) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx6p0 : (atClass (others allpacks) 6).all (inspectMiddle 6) = true := by decide +kernel

end Trip
