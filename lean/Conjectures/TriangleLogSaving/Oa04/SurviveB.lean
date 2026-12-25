import Conjectures.TriangleLogSaving.Oa04.SimdSurv

namespace OA04Proof

set_option maxHeartbeats 250000000 in
lemma surv_strong_25 : checkSimdFast 25 [] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_one_0 : checkSimdFast 0 [133] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_one_11 : checkSimdFast 11 [87] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_one_16 : checkSimdFast 16 [97] = true := by decide +kernel

end OA04Proof
