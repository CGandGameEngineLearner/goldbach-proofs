module

public import EHP.IntegratedParameterParseval

@[expose] public section

noncomputable section

open Complex Metric Set MeasureTheory Filter
open scoped Topology Real BigOperators ENNReal NNReal

namespace EHP

theorem normalized_square_root_derivative_at_zero (J H : ℂ → ℂ) (R : ℝ)
    (hR : 0 < R) (hJ : AnalyticOnNhd ℂ J (ball (0 : ℂ) R))
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R)) (hH0 : H 0 = 1)
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
    deriv H 0 = deriv J 0 / 2 := by
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hd := (hH 0 h0).differentiableAt.hasDerivAt.pow 2
  have he : (fun β => H β ^ 2) =ᶠ[𝓝 (0 : ℂ)] J := by
    filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
    exact hpow β hβ
  have heq := (hd.congr_of_eventuallyEq he.symm).unique
    (hJ 0 h0).differentiableAt.hasDerivAt
  simp only [hH0, Nat.cast_ofNat, one_pow, mul_one] at heq
  apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  simpa only [mul_comm] using heq

/-- The first two nonnegative Parseval terms give a quantitative mean
inequality. This proves the strict-variation implication without taking
second derivatives of an integral. -/
theorem analytic_jacobian_average_lower_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (J : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hinit : ∀ x, J x 0 = 1)
    (hne : ∀ x β, β ∈ ball (0 : ℂ) R → J x β ≠ 0) :
    μ univ + ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) ≤
    (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ := by
  have hR : 0 < R := hr.trans hrR
  choose H hH0 hHa hH using
    (fun x => exists_normalized_analytic_square_root (J x) R hR (ha x) (hne x) (hinit x))
  have hpow (x : X) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) : H x β ^ 2 = J x β :=
    (hH x β hβ).1
  rw [integrated_normalized_sqrt_parseval μ J H R r hr hrR ha hm hHa hH0 hpow]
  let a : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (r ^ (2 * k)) *
    ∫⁻ x, ENNReal.ofReal (‖iteratedDeriv k (H x) 0 / (k.factorial : ℂ)‖ ^ 2) ∂μ
  have ha0 : a 0 = μ univ := by
    simp [a, hH0]
  have ha1 : a 1 = ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) := by
    have hfirst (x : X) : deriv (H x) 0 = deriv (J x) 0 / 2 :=
      normalized_square_root_derivative_at_zero (J x) (H x) R hR (ha x) (hHa x)
        (hH0 x) (hpow x)
    have hnorm (x : X) : ‖deriv (J x) 0 / (2 : ℂ)‖ ^ 2 = ‖deriv (J x) 0‖ ^ 2 / 4 := by
      rw [norm_div, Complex.norm_ofNat, div_pow]
      norm_num
    simp only [a, Nat.mul_one, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one,
      div_one, hfirst, hnorm]
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    ac_rfl
  have Hle := sum_le_tsum (f := a) ({0, 1} : Finset ℕ)
  simpa only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), ha0, ha1] using Hle

theorem analytic_jacobian_average_strict {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (J : X → ℂ → ℂ) (R r : ℝ)
    (hr : 0 < r) (hrR : r < R)
    (ha : ∀ x, AnalyticOnNhd ℂ (J x) (ball (0 : ℂ) R))
    (hm : ∀ β ∈ ball (0 : ℂ) R, Measurable (fun x => J x β))
    (hinit : ∀ x, J x 0 = 1)
    (hne : ∀ x β, β ∈ ball (0 : ℂ) R → J x β ≠ 0)
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) :
    μ univ < (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ∫⁻ x, ENNReal.ofReal ‖J x (circleMap 0 r θ)‖ ∂μ := by
  have hp : 0 < ENNReal.ofReal (r ^ 2 / 4) *
      (∫⁻ x, ENNReal.ofReal (‖deriv (J x) 0‖ ^ 2) ∂μ) :=
    ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity), hpos⟩
  have H := analytic_jacobian_average_lower_bound μ J R r hr hrR ha hm hinit hne
  exact (ENNReal.lt_add_right (measure_ne_top μ univ) hp.ne').trans_le H

end EHP
