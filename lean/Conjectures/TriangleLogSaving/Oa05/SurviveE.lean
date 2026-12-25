import Conjectures.TriangleLogSaving.Oa05.SimdSurv

namespace OA05Proof

set_option maxHeartbeats 250000000 in
lemma surv_min_15 : checkSimdFast 29 [93, 104, 143] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_16 : checkSimdFast 17 [93, 159, 172] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_17 : checkSimdFast 35 [105, 114, 118] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_18 : checkSimdFast 13 [125, 164, 178] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_min_19 : checkSimdFast 45 [1, 22, 26, 126] = true := by decide +kernel

end OA05Proof
