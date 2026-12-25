import Conjectures.TriangleLogSaving.Oa05.SimdSurv

namespace OA05Proof

set_option maxHeartbeats 250000000 in
lemma surv_min_5 : checkSimdFast 28 [142] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_6 : checkSimdFast 40 [39, 160] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_7 : checkSimdFast 20 [66, 90] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_8 : checkSimdFast 48 [78, 153] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_9 : checkSimdFast 19 [145, 175] = true := by decide +kernel

end OA05Proof
