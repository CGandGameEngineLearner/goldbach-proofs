import Conjectures.TriangleLogSaving.Oa04.SimdSurv

namespace OA04Proof

set_option maxHeartbeats 250000000 in
lemma surv_one_21 : checkSimdFast 21 [85] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_one_28 : checkSimdFast 28 [142] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_one_53 : checkSimdFast 53 [91] = true := by decide +kernel

end OA04Proof
