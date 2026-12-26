import Conjectures.TriangleLogSaving.Ra01.Numbers0
import Conjectures.TriangleLogSaving.Ra01.LogCheck

namespace RAOne.LB

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma logs0 : rule0.logChecks (242553 / 10000) (-(23330949 / 25000000)) (-(108881 / 50000000)) (859250263 / 10000000) = true := by
  decide +kernel

lemma board0 (E : Fin 16 → Fin 32 → Bool) :
    (32:ℕ).factorial * (Real.exp (-(plan0.μ+2)) * rule0.toReal.boardScore E) ≤
      ((solutions (board (order (s:=0) (by decide)) E)).card : ℝ) := by
  have hp : 0 < rule0.toReal.p := by norm_num [Rule.toReal,rule0]
  have hl := rule0.checked_gain E (by decide) (by decide) hp logs0
  refine rule0.toReal.board_bound _ E valid0 compatible0 ?_ ?_
  · norm_num [Rule.toReal,rule0]
  · simpa only [plan0,Rat.cast_div,Rat.cast_ofNat] using hl

end RAOne.LB
