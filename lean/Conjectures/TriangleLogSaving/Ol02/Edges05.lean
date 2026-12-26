import Conjectures.TriangleLogSaving.Ol02.Quotient

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx4p2 : ((((atClass (others allpacks) 4).drop 248).drop 248).take 248).all (inspectMiddle 4) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx4p3 : ((((atClass (others allpacks) 4).drop 248).drop 248).drop 248).all (inspectMiddle 4) = true := by decide +kernel

end Trip

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma isol6 : singleBatch (others allpacks) 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma isol7 : singleBatch (others allpacks) 7 = true := by decide +kernel

end Trip
