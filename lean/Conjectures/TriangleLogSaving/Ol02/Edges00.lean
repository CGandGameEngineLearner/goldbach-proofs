import Conjectures.TriangleLogSaving.Ol02.Quotient

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx0p0 : ((atClass (others allpacks) 0).take 248).all (inspectMiddle 0) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx0p1 : (((atClass (others allpacks) 0).drop 248).take 248).all (inspectMiddle 0) = true := by decide +kernel

end Trip

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx1p0 : (atClass (others allpacks) 1).all (inspectMiddle 1) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx2p0 : (atClass (others allpacks) 2).all (inspectMiddle 2) = true := by decide +kernel

end Trip
