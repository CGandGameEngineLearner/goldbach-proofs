import Conjectures.TriangleLogSaving.Ol02.Quotient

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx3p2 : ((((atClass (others allpacks) 3).drop 248).drop 248).take 248).all (inspectMiddle 3) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma mx3p3 : ((((atClass (others allpacks) 3).drop 248).drop 248).drop 248).all (inspectMiddle 3) = true := by decide +kernel

end Trip

namespace Trip

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma isol4 : singleBatch (others allpacks) 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
lemma isol5 : singleBatch (others allpacks) 5 = true := by decide +kernel

end Trip
