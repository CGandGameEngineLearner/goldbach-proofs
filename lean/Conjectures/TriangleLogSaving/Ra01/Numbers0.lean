import Conjectures.TriangleLogSaving.Ra01.Tables0
import Conjectures.TriangleLogSaving.Ra01.Evaluate
import Conjectures.TriangleLogSaving.Ra01.Parameters0

namespace RAOne.LB
open Table

def rule0 : Rule ℚ 16 32 0 :=
  ⟨(47 / 50), (71 / 1000), 1, 10, 20, (407361 / 400000), (51159 / 500000), (228279 / 5000000), (63103641 / 10000000), (154347 / 10000000), (2804959 / 1000000), (132477 / 1000000), (1075729 / 1000000),
    (fun j => ([(26851591 / 10000000), (2492737 / 1250000), (65161 / 50000), (359973 / 400000), (6144281 / 10000000), (3934621 / 10000000), (1066591 / 5000000), (613451 / 10000000), (-(350043 / 5000000)), (-(1856141 / 10000000)), (-(288797 / 1000000)), (-(763859 / 2000000)), (-(4667633 / 10000000)), (-(1361571 / 2500000)), (-(6165587 / 10000000)), (-(341687 / 500000)), (-(7457349 / 10000000))] : List ℚ).getD j 0),
    (fun j => ([(-1), (-1), (-1), (-1), (-(726831 / 1000000)), (-(133731 / 200000)), (-(609459 / 1000000)), (-(549307 / 1000000)), (-(97641 / 200000)), (-(213059 / 500000)), (-(181483 / 500000)), (-(59727 / 200000)), (-(232991 / 1000000)), (-(165963 / 1000000)), (-(24427 / 250000)), (-(28887 / 1000000)), (39237 / 1000000), (3303 / 31250), (85637 / 500000), (237393 / 1000000), (75839 / 250000), (45861 / 125000), (21431 / 50000), (98507 / 200000), (561031 / 1000000), (126813 / 200000), (17773 / 25000), (395503 / 500000), (873917 / 1000000), (959357 / 1000000), (1047069 / 1000000), (568353 / 500000), (-1)] : List ℚ).getD j 0), (124203 / 100000)⟩

def result0 : ℚ := (97232621939941498416340616883123610626977473474005837649416232889113191924390471278264039502231720457 / 648290770729253371490324605342850906306316717317456932382510484457033500000000000000000000)
def baseExp0 : ℚ := (7907943781 / 2000000000000000000000)
def divisor0 : ℕ := 3806061391728

lemma compatible0 : rule0.toReal.Compatible plan0 := by
  unfold Rule.Compatible Rule.toReal rule0 plan0 Rule.score Plan.score
  norm_num

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
lemma calc0 : rule0.totalQ tabOuter0 tabInner0 = result0 := by
  decide +kernel

lemma exp0 : (baseExp0:ℝ) ≤ Real.exp (-(plan0.μ+2)) := by
  have h := exp_lower baseExp0 (-((242553 / 10000)+2)) 512 (by decide +kernel)
  simpa only [plan0, Rat.cast_neg, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using h

lemma positive0 : 0 ≤ result0 := by decide +kernel

lemma ratio0 : ((48:ℕ).factorial:ℚ) ≤
    divisor0 * ((16:ℕ).factorial * ((32:ℕ).factorial * (baseExp0 * result0))) := by
  decide +kernel

end RAOne.LB
