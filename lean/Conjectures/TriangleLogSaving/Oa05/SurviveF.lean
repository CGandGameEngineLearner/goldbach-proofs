import Conjectures.TriangleLogSaving.Oa05.SimdSurv

namespace OA05Proof

set_option maxHeartbeats 250000000 in
lemma surv_min_20 : checkSimdFast 60 [9, 60, 96, 161] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_21 : checkSimdFast 43 [43, 89, 118, 175] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_22 : checkSimdFast 63 [12, 16, 45, 64, 111, 118] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_23 : checkSimdFast 32 [63, 166, 173, 175, 176, 178] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_24 : checkSimdFast 33 [12, 18, 107, 125, 134, 144, 172] = true := by decide +kernel

end OA05Proof
