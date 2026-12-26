import Conjectures.TriangleLogSaving.Ol02.Quotient

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx4p0 : ((atClass (others allpacks) 4).take 248).all (inspectMiddle 4) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx4p1 : (((atClass (others allpacks) 4).drop 248).take 248).all (inspectMiddle 4) = true := by decide +kernel

end Trip

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma isol2 : singleBatch (others allpacks) 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma isol3 : singleBatch (others allpacks) 3 = true := by decide +kernel

end Trip
