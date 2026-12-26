import Conjectures.TriangleLogSaving.Ol02.Quotient

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx3p0 : ((atClass (others allpacks) 3).take 248).all (inspectMiddle 3) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx3p1 : (((atClass (others allpacks) 3).drop 248).take 248).all (inspectMiddle 3) = true := by decide +kernel

end Trip

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma isol0 : singleBatch (others allpacks) 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma isol1 : singleBatch (others allpacks) 1 = true := by decide +kernel

end Trip
