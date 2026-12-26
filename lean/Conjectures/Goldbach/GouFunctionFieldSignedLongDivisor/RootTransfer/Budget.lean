import Conjectures.Goldbach.GouFunctionFieldSignedLongDivisor.RootTransfer.TowerPass

/-!
# Two-point budget at the frozen field size

With c = (7/5)^8 all split weights are rational. The exponent of the
field size at u = 5/8 is 11/96. Raising the endpoint inequality to the
eighth power turns (10^12)^(11/96) into 10^11.
-/

noncomputable section
open scoped Classical BigOperators
open LongDivisor

namespace RootTransfer.Budget

def scale : ℝ := (7/5 : ℝ)^8

theorem scale_gt : 1 < scale := by unfold scale; norm_num

theorem scale_pos : 0 < scale := zero_lt_one.trans scale_gt

theorem scale_pow (t : ℝ) (n : ℕ) (ht : 8 * t = (n:ℝ)) :
    scale ^ t = (7/5:ℝ)^n := by
  unfold scale
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 7/5)]
  push_cast
  rw [ht,Real.rpow_natCast]

theorem mask_eq : mask scale = maskBaseXY (7/5) ((7/5)^7) := by
  unfold mask
  rw [scale_pow _ 1 (by norm_num),pow_one,scale_pow _ 7 (by norm_num)]

theorem mask_ge : 1 ≤ mask scale := by
  rw [mask_eq]
  unfold maskBaseXY
  norm_num

theorem state_eq :
    stateBase scale = 7/5 * (1+((7/5:ℝ)^8)⁻¹) * (1/(1-((7/5:ℝ)^4)⁻¹)) := by
  unfold stateBase decayC
  rw [scale_pow (1/8) 1 (by norm_num),pow_one,Real.rpow_neg scale_pos.le,
    Real.rpow_neg scale_pos.le,Real.rpow_one,scale_pow (1/2) 4 (by norm_num)]
  rfl

theorem screen_state : screenBase * stateBase scale ≤ 203/100 := by
  rw [state_eq]
  unfold screenBase
  norm_num

theorem mask_state : mask scale * scale ^ ((3:ℝ)/4) * stateBase scale ≤ 42 := by
  rw [mask_eq,state_eq,scale_pow _ 6 (by norm_num)]
  unfold maskBaseXY
  norm_num

theorem endpoint :
    (203/100:ℝ) * (42:ℝ)^((5:ℝ)/8) ≤
      (9/10:ℝ) * ((10:ℝ)^12)^(((5:ℝ)/8)/4-1/24) := by
  refine le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by positivity) ?_
  rw [mul_pow,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 42),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 10^12),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 10)]
  norm_num

theorem price (q : ℝ) (hq : (10:ℝ)^12 ≤ q) (u : ℝ) (hu : (5:ℝ)/8 ≤ u) :
    screenBase * stateBase scale * (mask scale * scale ^ ((3:ℝ)/4) * stateBase scale) ^ u ≤
      (9/10:ℝ) * q ^ (u / 4 - 1 / 24) := by
  have hq0 : (0:ℝ) < 10^12 := by norm_num
  have hE := stateBase_pos scale_gt
  have hc := scale_pos
  have hw := mask_pos scale_gt
  have hB : (42:ℝ) ≤ ((10:ℝ)^12) ^ ((1:ℝ)/4) := by
    refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) ?_
    rw [← Real.rpow_mul_natCast hq0.le,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 10)]
    norm_num
  calc
    _ ≤ 203/100 * (42:ℝ)^u :=
      mul_le_mul screen_state (Real.rpow_le_rpow (by positivity) mask_state (by linarith))
        (by positivity) (by norm_num)
    _ = 203/100 * (42:ℝ)^((5:ℝ)/8) * (42:ℝ)^(u-5/8) := by
      rw [mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 42),add_sub_cancel]
    _ ≤ 9/10 * ((10:ℝ)^12)^(((5:ℝ)/8)/4-1/24) *
        (((10:ℝ)^12) ^ ((1:ℝ)/4)) ^ (u-5/8) :=
      mul_le_mul endpoint (Real.rpow_le_rpow (by norm_num) hB (sub_nonneg.mpr hu))
        (by positivity) (by positivity)
    _ = 9/10 * ((10:ℝ)^12) ^ (u/4-1/24) := by
      rw [← Real.rpow_mul hq0.le,mul_assoc,← Real.rpow_add hq0]
      congr 2
      ring
    _ ≤ 9/10 * q ^ (u/4-1/24) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq0.le hq (by linarith)) (by norm_num)

end RootTransfer.Budget
