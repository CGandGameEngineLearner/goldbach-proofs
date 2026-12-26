import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
private theorem integralKernel {u a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < u) :
    (∫ t in a..b, 1 / (t * (u - t))) =
      (1 / u) * Real.log ((b * (u-a)) / (a * (u-b))) := by
  have hu := ha.trans (hab.trans hb)
  have h1 := ha.trans hab
  have h2 := sub_pos.mpr hb
  have h3 := sub_pos.mpr (hab.trans hb)
  have he : (b * (u-a)) / (a * (u-b)) = (b/(u-b)) / (a/(u-a)) := by
    field_simp
  rw [he,Real.log_div (div_pos h1 h2).ne' (div_pos ha h3).ne',mul_sub]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (1 / u) * Real.log (t / (u - t))) ?_ ?_
  · intro t ht
    rw [Set.uIcc_of_le hab.le] at ht
    have hp := ha.trans_le ht.1
    have hq := sub_pos.mpr (ht.2.trans_lt hb)
    have hrat := (hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_sub u) hq.ne'
    convert (hrat.log (div_pos hp hq).ne').const_mul (1 / u) using 1
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    have hc : ContinuousOn (fun t : ℝ => t * (u - t)) (Set.Icc a b) := by fun_prop
    exact continuousOn_const.div hc (fun t ht =>
      (mul_pos (ha.trans_le ht.1) (sub_pos.mpr (ht.2.trans_lt hb))).ne')

theorem Conjectures.Goldbach.RoughS0SemiprimeTwinVstarIntegralCore : (by
  classical
  exact
    ((∫ t in (1 / (Real.exp 1 + 1))..(1 / 2 : ℝ), 1 / (t * (1 - t))) = 1) ∧
    ((2 < Real.exp 1 + 1 ∧ Real.exp 1 + 1 < 4) ∧
      1 < 4 / (Real.exp 1 + 1)) ∧
    (let Ebal : ℝ → ℝ := fun v => 1 / Real.log (v - 1);
      (∀ v : ℝ, 2 < v → v ≤ 4 → (Ebal v = 1 ↔ v = Real.exp 1 + 1)) ∧
      StrictAntiOn Ebal (Set.Ioc 2 4)) ∧
    (∀ (N2 L p : ℝ), 0 < N2 → 0 < L → 1 ≤ p →
      (N2 / L) * L ^ p = N2 * L ^ (p - 1))) := by
  have h1 : 2 < Real.exp 1 + 1 := by linarith [Real.exp_one_gt_d9]
  have h2 : Real.exp 1 + 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hp : 0 < Real.exp 1 + 1 := by linarith
  refine ⟨?_,⟨⟨h1,h2⟩,(lt_div_iff₀ hp).mpr (by linarith)⟩,?_,?_⟩
  · have h : 1/(Real.exp 1+1) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) h1
    rw [integralKernel (by positivity) h (by norm_num : (1:ℝ)/2 < 1)]
    rw [show (1/2:ℝ)*(1-1/(Real.exp 1+1))/(1/(Real.exp 1+1)*(1-1/2)) = Real.exp 1 by
      field_simp
      <;> ring,Real.log_exp]
    norm_num
  · intro E
    constructor
    · intro v hv _
      have hl := Real.log_pos (by linarith : 1 < v-1)
      unfold E
      rw [div_eq_iff hl.ne',one_mul]
      constructor
      · intro hh
        have hh' := congrArg Real.exp hh
        rw [Real.exp_log (by linarith : 0 < v-1)] at hh'
        linarith
      · rintro rfl
        rw [add_sub_cancel_right,Real.log_exp]
    · intro x hx y hy hxy
      exact one_div_lt_one_div_of_lt (Real.log_pos (by linarith [hx.1]))
        (Real.log_lt_log (by linarith [hx.1]) (by linarith))
  · intro N L p _ hL _
    rw [Real.rpow_sub hL,Real.rpow_one]
    ring
