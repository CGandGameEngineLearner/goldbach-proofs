import Mathlib

/-!
Elementary numerical residual: for every real `x1 ≥ 3000`,
`x1 * 379.6 * (x1 / 5.573412) ^ 1.52 * exp (-(1.89 * √(x1 / 5.573412))) ≤ 9e-7`.

Route: put `y = x1 / 5.573412 ≥ 1` and `t = √y`.  Since `1.52 ≤ 2` and `y ≥ 1`,
`y ^ 1.52 ≤ y ^ 2 = t ^ 4`, and `x1 = 5.573412 * t ^ 2`, so the expression is at most
`379.6 * 5.573412 * t ^ 6 * exp (-1.89 t)`.  For `t ≥ 23.2` the function
`t ↦ t ^ 6 * exp (-1.89 t)` is decreasing, which is proved without calculus from
`log u ≤ u - 1`; `23.2 ≤ √(3000 / 5.573412)` is a rational check.  Finally
`exp (-43.848) ≤ exp (-43) ≤ 1 / 2.7 ^ 43` from `2.7 < exp 1`, and the remaining
inequality between rational numbers is closed by `norm_num`.
-/

namespace Conjectures.Cuts.Task2b1e25530fddc075abe442c0_aux

/-- `t ^ 6 * exp (-1.89 t)` is decreasing for `t ≥ 23.2`. -/
lemma pow_exp_antitone {t : ℝ} (ht : (23.2 : ℝ) ≤ t) :
    t ^ 6 * Real.exp (-(1.89 * t)) ≤ (23.2 : ℝ) ^ 6 * Real.exp (-(1.89 * 23.2)) := by
  have hs : (0 : ℝ) < 23.2 := by norm_num
  have ht0 : 0 < t := lt_of_lt_of_le hs ht
  have hlog : Real.log (t / 23.2) ≤ t / 23.2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht0 hs)
  have h6 : 6 * Real.log (t / 23.2) ≤ 1.89 * (t - 23.2) := by
    have h1 : 6 * Real.log (t / 23.2) ≤ 6 * (t / 23.2 - 1) := by linarith
    have h2 : 6 * (t / 23.2 - 1) = 6 / 23.2 * (t - 23.2) := by ring
    have h3 : 6 / 23.2 * (t - 23.2) ≤ 1.89 * (t - 23.2) :=
      mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ) / 23.2 ≤ 1.89) (by linarith)
    linarith
  have hpow : (t / 23.2) ^ 6 ≤ Real.exp (1.89 * (t - 23.2)) := by
    have he : (t / 23.2) ^ 6 = Real.exp (6 * Real.log (t / 23.2)) := by
      rw [← Real.exp_log (pow_pos (div_pos ht0 hs) 6), Real.log_pow]; norm_num
    rw [he]
    exact Real.exp_le_exp.mpr h6
  have key : (t / 23.2) ^ 6 * Real.exp (-(1.89 * (t - 23.2))) ≤ 1 := by
    calc (t / 23.2) ^ 6 * Real.exp (-(1.89 * (t - 23.2)))
        ≤ Real.exp (1.89 * (t - 23.2)) * Real.exp (-(1.89 * (t - 23.2))) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = Real.exp (1.89 * (t - 23.2) + -(1.89 * (t - 23.2))) := by rw [← Real.exp_add]
      _ = 1 := by rw [add_neg_cancel, Real.exp_zero]
  have hexp : Real.exp (-(1.89 * t)) =
      Real.exp (-(1.89 * 23.2)) * Real.exp (-(1.89 * (t - 23.2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfac : t ^ 6 = (23.2 : ℝ) ^ 6 * (t / 23.2) ^ 6 := by field_simp
  calc t ^ 6 * Real.exp (-(1.89 * t))
      = ((23.2 : ℝ) ^ 6 * ((t / 23.2) ^ 6 * Real.exp (-(1.89 * (t - 23.2))))) *
          Real.exp (-(1.89 * 23.2)) := by rw [hfac, hexp]; ring
    _ ≤ ((23.2 : ℝ) ^ 6 * 1) * Real.exp (-(1.89 * 23.2)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left key (by positivity)) (Real.exp_pos _).le
    _ = (23.2 : ℝ) ^ 6 * Real.exp (-(1.89 * 23.2)) := by ring

/-- Numerical bound for the exponential factor at `t = 23.2`. -/
lemma exp_at_base : Real.exp (-(1.89 * (23.2 : ℝ))) ≤ 1 / (2.7 : ℝ) ^ 43 := by
  have h1 : Real.exp (-(1.89 * (23.2 : ℝ))) ≤ Real.exp (-(43 : ℝ)) :=
    Real.exp_le_exp.mpr (by norm_num)
  have h2 : Real.exp (-(43 : ℝ)) = (Real.exp 1 ^ 43)⁻¹ := by
    rw [Real.exp_neg, ← Real.exp_nat_mul]
    norm_num
  refine h1.trans ?_
  rw [h2]
  have h4 : (2.7 : ℝ) ^ 43 ≤ Real.exp 1 ^ 43 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 43
  calc (Real.exp 1 ^ 43)⁻¹ ≤ ((2.7 : ℝ) ^ 43)⁻¹ := inv_anti₀ (by positivity) h4
    _ = 1 / (2.7 : ℝ) ^ 43 := (one_div _).symm

end Conjectures.Cuts.Task2b1e25530fddc075abe442c0_aux

theorem Conjectures.Cuts.Task2b1e25530fddc075abe442c0 :
    ∀ (x1 : ℝ), (3000 : ℝ) ≤ x1 → x1 * (379.6 * (x1 / 5.573412) ^ (152 / 100 : ℝ) * Real.exp (-(1.89 * √(x1 / 5.573412)))) ≤ 9e-7 := by
  intro x1 hx
  have hR : (0 : ℝ) < 5.573412 := by norm_num
  have hdiv : (3000 : ℝ) / 5.573412 ≤ x1 / 5.573412 :=
    div_le_div_of_nonneg_right hx hR.le
  have hy1 : (1 : ℝ) ≤ x1 / 5.573412 := by
    have : (1 : ℝ) ≤ 3000 / 5.573412 := by norm_num
    linarith
  have hy0 : (0 : ℝ) ≤ x1 / 5.573412 := le_trans zero_le_one hy1
  have hxpow : (x1 / 5.573412) ^ (152 / 100 : ℝ) ≤ (x1 / 5.573412) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have ht : (23.2 : ℝ) ≤ Real.sqrt (x1 / 5.573412) := by
    rw [Real.le_sqrt' (by norm_num)]
    have : (23.2 : ℝ) ^ 2 ≤ 3000 / 5.573412 := by norm_num
    linarith
  have hsq : Real.sqrt (x1 / 5.573412) ^ 2 = x1 / 5.573412 := Real.sq_sqrt hy0
  have hstep1 : x1 * (379.6 * (x1 / 5.573412) ^ (152 / 100 : ℝ) *
        Real.exp (-(1.89 * √(x1 / 5.573412)))) ≤
      x1 * (379.6 * (x1 / 5.573412) ^ (2 : ℝ) *
        Real.exp (-(1.89 * √(x1 / 5.573412)))) := by
    have hx0 : (0 : ℝ) ≤ x1 := by linarith
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxpow (by norm_num)) (Real.exp_pos _).le) hx0
  have hstep2 : x1 * (379.6 * (x1 / 5.573412) ^ (2 : ℝ) *
        Real.exp (-(1.89 * √(x1 / 5.573412)))) =
      379.6 * 5.573412 * (Real.sqrt (x1 / 5.573412)) ^ 6 *
        Real.exp (-(1.89 * Real.sqrt (x1 / 5.573412))) := by
    set t := Real.sqrt (x1 / 5.573412)
    have hx1 : x1 = 5.573412 * (x1 / 5.573412) := by field_simp
    have hy : x1 / 5.573412 = t ^ 2 := hsq.symm
    rw [hx1, Real.rpow_two, hy]
    ring
  have hstep3 : 379.6 * 5.573412 * (Real.sqrt (x1 / 5.573412)) ^ 6 *
        Real.exp (-(1.89 * Real.sqrt (x1 / 5.573412))) ≤
      379.6 * 5.573412 * ((23.2 : ℝ) ^ 6 * Real.exp (-(1.89 * 23.2))) := by
    have hmono := Conjectures.Cuts.Task2b1e25530fddc075abe442c0_aux.pow_exp_antitone ht
    have hnn : (0 : ℝ) ≤ 379.6 * 5.573412 := by norm_num
    calc 379.6 * 5.573412 * (Real.sqrt (x1 / 5.573412)) ^ 6 *
          Real.exp (-(1.89 * Real.sqrt (x1 / 5.573412)))
        = (379.6 * 5.573412) * ((Real.sqrt (x1 / 5.573412)) ^ 6 *
            Real.exp (-(1.89 * Real.sqrt (x1 / 5.573412)))) := by ring
      _ ≤ (379.6 * 5.573412) * ((23.2 : ℝ) ^ 6 * Real.exp (-(1.89 * 23.2))) :=
          mul_le_mul_of_nonneg_left hmono hnn
  have hstep4 : (379.6 * 5.573412) * ((23.2 : ℝ) ^ 6 * Real.exp (-(1.89 * 23.2))) ≤ 9e-7 := by
    have he := Conjectures.Cuts.Task2b1e25530fddc075abe442c0_aux.exp_at_base
    have hnn : (0 : ℝ) ≤ (379.6 * 5.573412) * (23.2 : ℝ) ^ 6 := by positivity
    have h5 : (379.6 * 5.573412) * ((23.2 : ℝ) ^ 6 * Real.exp (-(1.89 * 23.2))) ≤
        (379.6 * 5.573412) * ((23.2 : ℝ) ^ 6 * (1 / (2.7 : ℝ) ^ 43)) := by
      calc (379.6 * 5.573412) * ((23.2 : ℝ) ^ 6 * Real.exp (-(1.89 * 23.2)))
          = ((379.6 * 5.573412) * (23.2 : ℝ) ^ 6) * Real.exp (-(1.89 * 23.2)) := by ring
        _ ≤ ((379.6 * 5.573412) * (23.2 : ℝ) ^ 6) * (1 / (2.7 : ℝ) ^ 43) :=
          mul_le_mul_of_nonneg_left he hnn
        _ = (379.6 * 5.573412) * ((23.2 : ℝ) ^ 6 * (1 / (2.7 : ℝ) ^ 43)) := by ring
    have h6 : (379.6 * 5.573412) * ((23.2 : ℝ) ^ 6 * (1 / (2.7 : ℝ) ^ 43)) ≤ 9e-7 := by norm_num
    linarith
  linarith [hstep1, hstep2, hstep3, hstep4]
