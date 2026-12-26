import Conjectures.TriangleLogSaving.Ra01.Numbers2
import Conjectures.TriangleLogSaving.Ra01.LogCheck

namespace RAOne.LB

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma logs2 : rule2.logChecks (23931 / 2000) (-(23527787 / 25000000)) (-(169909 / 100000000)) (976368421 / 10000000) = true := by
  decide +kernel

lemma board2 (E : Fin 8 → Fin 35 → Bool) :
    (35:ℕ).factorial * (Real.exp (-(plan2.μ+2)) * rule2.toReal.boardScore E) ≤
      ((solutions (board (order (s:=19) (by decide)) E)).card : ℝ) := by
  have hp : 0 < rule2.toReal.p := by norm_num [Rule.toReal,rule2]
  have hl := rule2.checked_gain E (by decide) (by decide) hp logs2
  refine rule2.toReal.board_bound _ E valid2 compatible2 ?_ ?_
  · norm_num [Rule.toReal,rule2]
  · simpa only [plan2,Rat.cast_div,Rat.cast_ofNat] using hl

end RAOne.LB
