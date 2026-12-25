import Conjectures.TriangleLogSaving.Oa05.SimdSurv

namespace OA05Proof

set_option maxHeartbeats 250000000 in
lemma surv_min_25 : checkSimdFast 26 [33, 79, 95, 96, 168, 172, 175] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_26 : checkSimdFast 39 [3, 33, 39, 63, 81, 93, 118, 167] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_27 : checkSimdFast 52 [19, 21, 64, 73, 76, 103, 176, 178] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_28 : checkSimdFast 22 [23, 33, 60, 72, 79, 96, 172, 175] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_29 : checkSimdFast 14 [33, 73, 79, 96, 105, 172, 174, 175] = true := by decide +kernel

end OA05Proof
