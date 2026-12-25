import Conjectures.TriangleLogSaving.Oa05.SimdSurv

namespace OA05Proof

set_option maxHeartbeats 250000000 in
lemma surv_min_10 : checkSimdFast 12 [10, 66, 125] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_11 : checkSimdFast 5 [11, 131, 160] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_12 : checkSimdFast 3 [16, 53, 132] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_13 : checkSimdFast 27 [65, 146, 178] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_14 : checkSimdFast 49 [93, 95, 171] = true := by decide +kernel

end OA05Proof
