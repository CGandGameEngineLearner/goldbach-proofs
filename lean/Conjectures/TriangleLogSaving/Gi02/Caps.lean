import Conjectures.TriangleLogSaving.Gi02.Base

open Finset Filter Real DR
open scoped Topology Classical

namespace PhaseWin

theorem caps (B : ℝ) (hB : 0 < B) : ∃ K : ℝ, 0 < K ∧
    ∀ d x t : ℝ, 0 ≤ d → 0 < x → 1 ≤ t →
    d*x*t^3 ≤ B*x*(Real.sqrt (d*x)*t^2+x) → d*t^2 ≤ K*x := by
  refine ⟨B^2 + 2*B, by positivity, ?_⟩
  intro d x t hd hx ht h
  have ht' : 0 < t := by linarith
  have hy := mul_nonneg (sq_nonneg (Real.sqrt (d*x)*t - B*x)) ht'.le
  rw [sub_sq, mul_pow, Real.sq_sqrt (by positivity)] at hy
  apply le_of_mul_le_mul_right _ (mul_pos hx ht')
  linarith only [hy, h, mul_le_mul_of_nonneg_left ht (show 0 ≤ B*x^2 by positivity)]

theorem powers : ∀ᶠ x : ℕ in atTop, ∃ t : ℝ, 1 ≤ t ∧ t^8 = log x ∧
    (log x)^((17:ℝ)/8) = t^17 ∧ (log x)^((1:ℝ)/4) = t^2 := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with x hx
  change 1 ≤ log x at hx
  have hx' : 0 ≤ log x := by linarith
  refine ⟨log x ^ ((1:ℝ)/8), Real.one_le_rpow hx (by norm_num), ?_, ?_, ?_⟩
  · rw [← Real.rpow_mul_natCast hx']
    norm_num
  · rw [← Real.rpow_mul_natCast hx']
    norm_num
  · rw [← Real.rpow_mul_natCast hx']
    norm_num

end PhaseWin
