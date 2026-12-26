import Conjectures.TriangleLogSaving.Ra01.Tables3
import Conjectures.TriangleLogSaving.Ra01.Evaluate
import Conjectures.TriangleLogSaving.Ra01.Parameters3

namespace RAOne.LB
open Table

def rule3 : Rule ℚ 8 29 13 :=
  ⟨(17 / 20), (69 / 1000), (6 / 13), 8, 18, (6250817 / 1250000), (306217 / 156250), (768539 / 2000000), (235924323 / 5000000), (1631601 / 10000000), (188765117 / 10000000), (14853153 / 10000000), (7499403 / 1000000),
    (fun j => ([(8179859 / 10000000), (534659 / 1000000), (3158707 / 10000000), (344761 / 2500000), (-(11891 / 1000000)), (-(88167 / 625000)), (-(50899 / 200000)), (-(1777501 / 5000000)), (-(558069 / 1250000))] : List ℚ).getD j 0),
    (fun j => ([(-1), (-1), (-1), (-1), (-1), (-1), (-(604989 / 1000000)), (-(134157 / 250000)), (-(467283 / 1000000)), (-(49591 / 125000)), (-(64987 / 200000)), (-(126271 / 500000)), (-(181291 / 1000000)), (-(28219 / 250000)), (-(46057 / 1000000)), (21669 / 1000000), (91787 / 1000000), (81857 / 500000), (58311 / 250000), (299117 / 1000000), (365873 / 1000000), (218629 / 500000), (8014 / 15625), (295247 / 500000), (668711 / 1000000), (186783 / 250000), (-1), (-1), (-1), (-1)] : List ℚ).getD j 0), (-(363 / 40000))⟩

def result3 : ℚ := (186133419208328857317575415950302902247250238988446084499020634601675221 / 3152832731531794600195901922492147896805079087500000000000000000)
def baseExp3 : ℚ := (4405266643233971 / 2500000000000000000000)
def divisor3 : ℕ := 371498

lemma compatible3 : rule3.toReal.Compatible plan3 := by
  unfold Rule.Compatible Rule.toReal rule3 plan3 Rule.score Plan.score
  norm_num

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
lemma calc3 : rule3.totalQ tabOuter3 tabInner3 = result3 := by
  decide +kernel

lemma exp3 : (baseExp3:ℝ) ≤ Real.exp (-(plan3.μ+2)) := by
  have h := exp_lower baseExp3 (-((1406 / 125)+2)) 512 (by decide +kernel)
  simpa only [plan3, Rat.cast_neg, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using h

lemma positive3 : 0 ≤ result3 := by decide +kernel

lemma ratio3 : ((37:ℕ).factorial:ℚ) ≤
    divisor3 * ((8:ℕ).factorial * ((29:ℕ).factorial * (baseExp3 * result3))) := by
  decide +kernel

end RAOne.LB
