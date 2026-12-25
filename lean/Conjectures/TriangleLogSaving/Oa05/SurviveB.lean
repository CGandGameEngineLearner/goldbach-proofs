import Conjectures.TriangleLogSaving.Oa05.SimdSurv

namespace OA05Proof

set_option maxHeartbeats 250000000 in
lemma surv_min_0 : checkSimdFast 21 [85] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_1 : checkSimdFast 11 [87] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_2 : checkSimdFast 53 [91] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_3 : checkSimdFast 16 [97] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_4 : checkSimdFast 0 [133] = true := by decide +kernel

end OA05Proof
