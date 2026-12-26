import Conjectures.TriangleLogSaving.Ra01.Numbers1
import Conjectures.TriangleLogSaving.Ra01.LogCheck

namespace RAOne.LB

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma logs1 : rule1.logChecks (121723 / 10000) (-(23527787 / 25000000)) (-(169909 / 100000000)) (974300421 / 10000000) = true := by
  decide +kernel

lemma board1 (E : Fin 8 → Fin 35 → Bool) :
    (35:ℕ).factorial * (Real.exp (-(plan1.μ+2)) * rule1.toReal.boardScore E) ≤
      ((solutions (board (order (s:=19) (by decide)) E)).card : ℝ) := by
  have hp : 0 < rule1.toReal.p := by norm_num [Rule.toReal,rule1]
  have hl := rule1.checked_gain E (by decide) (by decide) hp logs1
  refine rule1.toReal.board_bound _ E valid1 compatible1 ?_ ?_
  · norm_num [Rule.toReal,rule1]
  · simpa only [plan1,Rat.cast_div,Rat.cast_ofNat] using hl

end RAOne.LB
