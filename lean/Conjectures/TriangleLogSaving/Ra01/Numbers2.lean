import Conjectures.TriangleLogSaving.Ra01.Tables2
import Conjectures.TriangleLogSaving.Ra01.Evaluate
import Conjectures.TriangleLogSaving.Ra01.Parameters2

namespace RAOne.LB
open Table

def rule2 : Rule ℚ 8 35 19 :=
  ⟨(91 / 100), (31 / 500), (9 / 19), 9, 21, (25577267 / 5000000), (5331423 / 2500000), (1581773 / 5000000), (560467181 / 10000000), (712639 / 5000000), (13029271 / 625000), (5148887 / 2500000), (1741881 / 200000),
    (fun j => ([(1184803 / 2000000), (395129 / 1000000), (2314731 / 10000000), (114713 / 1250000), (-(59989 / 2000000)), (-(68911 / 500000)), (-(146567 / 625000)), (-(402601 / 1250000)), (-(4020643 / 10000000))] : List ℚ).getD j 0),
    (fun j => ([(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-(614899 / 1000000)), (-(139211 / 250000)), (-(249139 / 500000)), (-(439377 / 1000000)), (-(380409 / 1000000)), (-(160863 / 500000)), (-(262871 / 1000000)), (-(202103 / 1000000)), (-(70109 / 500000)), (-(79433 / 1000000)), (-(5167 / 250000)), (37567 / 1000000), (96649 / 1000000), (777 / 5000), (53749 / 250000), (277763 / 1000000), (34081 / 100000), (398661 / 1000000), (45573 / 100000), (64327 / 125000), (287163 / 500000), (158543 / 250000), (693863 / 1000000), (-1), (-1), (-1), (-1), (-1), (-1)] : List ℚ).getD j 0), (21573 / 1000000)⟩

def result2 : ℚ := (209380819514424109337799039166119077007263769910113746548056959180633643303449475049607739764431177314981388396939 / 843145154224752814994160441823268161142259442926003164389568777001297496826555416697250000000000000000000)
def baseExp2 : ℚ := (4299281733666489 / 5000000000000000000000)
def divisor2 : ℕ := 679779

lemma compatible2 : rule2.toReal.Compatible plan2 := by
  unfold Rule.Compatible Rule.toReal rule2 plan2 Rule.score Plan.score
  norm_num

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
lemma calc2 : rule2.totalQ tabOuter2 tabInner2 = result2 := by
  decide +kernel

lemma exp2 : (baseExp2:ℝ) ≤ Real.exp (-(plan2.μ+2)) := by
  have h := exp_lower baseExp2 (-((23931 / 2000)+2)) 512 (by decide +kernel)
  simpa only [plan2, Rat.cast_neg, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using h

lemma positive2 : 0 ≤ result2 := by decide +kernel

lemma ratio2 : ((43:ℕ).factorial:ℚ) ≤
    divisor2 * ((8:ℕ).factorial * ((35:ℕ).factorial * (baseExp2 * result2))) := by
  decide +kernel

end RAOne.LB
