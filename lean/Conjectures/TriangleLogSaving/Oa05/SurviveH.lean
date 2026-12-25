import Conjectures.TriangleLogSaving.Oa05.SimdSurv

namespace OA05Proof

set_option maxHeartbeats 250000000 in
lemma surv_min_30 : checkSimdFast 41 [33, 82, 95, 126, 128, 136, 147, 161] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_31 : checkSimdFast 46 [26, 44, 50, 72, 73, 86, 96, 118, 126, 160, 172] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_32 : checkSimdFast 31 [29, 44, 50, 66, 95, 96, 105, 113, 136, 159, 160] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_33 : checkSimdFast 55 [12, 16, 33, 44, 45, 52, 72, 88, 90, 118, 131, 165] = true := by decide +kernel

end OA05Proof
