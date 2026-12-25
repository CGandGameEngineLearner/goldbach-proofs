import Conjectures.TriangleLogSaving.Oa05.SimdSurv

namespace OA05Proof

set_option maxHeartbeats 250000000 in
lemma surv_strong_8 : checkSimdFast 8 [] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_strong_9 : checkSimdFast 9 [] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_strong_23 : checkSimdFast 23 [] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_strong_24 : checkSimdFast 24 [] = true := by decide +kernel

set_option maxHeartbeats 250000000 in
lemma surv_strong_25 : checkSimdFast 25 [] = true := by decide +kernel

end OA05Proof
