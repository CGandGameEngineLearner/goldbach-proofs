import Conjectures.TriangleLogSaving.Ra01.Numbers3
import Conjectures.TriangleLogSaving.Ra01.LogCheck

namespace RAOne.LB

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
lemma logs3 : rule3.logChecks (1406 / 125) (-(23330949 / 25000000)) (-(108881 / 50000000)) (189206389 / 2500000) = true := by
  decide +kernel

lemma board3 (E : Fin 8 → Fin 29 → Bool) :
    (29:ℕ).factorial * (Real.exp (-(plan3.μ+2)) * rule3.toReal.boardScore E) ≤
      ((solutions (board (order (s:=13) (by decide)) E)).card : ℝ) := by
  have hp : 0 < rule3.toReal.p := by norm_num [Rule.toReal,rule3]
  have hl := rule3.checked_gain E (by decide) (by decide) hp logs3
  refine rule3.toReal.board_bound _ E valid3 compatible3 ?_ ?_
  · norm_num [Rule.toReal,rule3]
  · simpa only [plan3,Rat.cast_div,Rat.cast_ofNat] using hl

end RAOne.LB
