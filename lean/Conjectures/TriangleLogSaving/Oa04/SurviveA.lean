import Conjectures.TriangleLogSaving.Oa04.SimdSurv

namespace OA04Proof

set_option maxHeartbeats 250000000 in
lemma surv_strong_8 : checkSimdFast 8 [] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_strong_9 : checkSimdFast 9 [] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_strong_23 : checkSimdFast 23 [] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_strong_24 : checkSimdFast 24 [] = true := by decide +kernel

end OA04Proof
