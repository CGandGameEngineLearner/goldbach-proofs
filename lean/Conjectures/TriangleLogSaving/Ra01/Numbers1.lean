import Conjectures.TriangleLogSaving.Ra01.Tables1
import Conjectures.TriangleLogSaving.Ra01.Evaluate
import Conjectures.TriangleLogSaving.Ra01.Parameters1

namespace RAOne.LB
open Table

def rule1 : Rule ℚ 8 35 19 :=
  ⟨(23 / 25), (8 / 125), (9 / 19), 10, 19, (57598373 / 10000000), (27171317 / 10000000), (50707 / 100000), (160207323 / 2500000), (1505113 / 10000000), (210714229 / 10000000), (4738319 / 10000000), (9399771 / 1000000),
    (fun j => ([(586493 / 1000000), (973051 / 2500000), (451129 / 2000000), (858619 / 10000000), (-(359031 / 10000000)), (-(287461 / 2000000)), (-(1202079 / 5000000)), (-(1639947 / 5000000)), (-(254983 / 625000))] : List ℚ).getD j 0),
    (fun j => ([(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-(537637 / 1000000)), (-(120049 / 250000)), (-(422293 / 1000000)), (-(90993 / 250000)), (-(61119 / 200000)), (-(247733 / 1000000)), (-(190243 / 1000000)), (-(132017 / 1000000)), (-(73303 / 1000000)), (-(3799 / 250000)), (10711 / 250000), (101677 / 1000000), (79923 / 500000), (217799 / 1000000), (279363 / 1000000), (342043 / 1000000), (403087 / 1000000), (232317 / 500000), (528479 / 1000000), (297497 / 500000), (664063 / 1000000), (-1), (-1), (-1), (-1), (-1), (-1), (-1)] : List ℚ).getD j 0), (27337 / 1000000)⟩

def result1 : ℚ := (272140998478775553673921857430110918032842113032891008784725518407246933428444663683298304591 / 860285781568796284087237861037568331665546466112991260171500777860000000000000000000)
def baseExp1 : ℚ := (6992199360644441 / 10000000000000000000000)
def divisor1 : ℕ := 656240

lemma compatible1 : rule1.toReal.Compatible plan1 := by
  unfold Rule.Compatible Rule.toReal rule1 plan1 Rule.score Plan.score
  norm_num

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
lemma calc1 : rule1.totalQ tabOuter1 tabInner1 = result1 := by
  decide +kernel

lemma exp1 : (baseExp1:ℝ) ≤ Real.exp (-(plan1.μ+2)) := by
  have h := exp_lower baseExp1 (-((121723 / 10000)+2)) 512 (by decide +kernel)
  simpa only [plan1, Rat.cast_neg, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using h

lemma positive1 : 0 ≤ result1 := by decide +kernel

lemma ratio1 : ((43:ℕ).factorial:ℚ) ≤
    divisor1 * ((8:ℕ).factorial * ((35:ℕ).factorial * (baseExp1 * result1))) := by
  decide +kernel

end RAOne.LB
