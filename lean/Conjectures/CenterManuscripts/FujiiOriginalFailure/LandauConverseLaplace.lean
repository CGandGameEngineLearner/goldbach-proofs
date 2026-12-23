import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex MeasureTheory Metric Filter ProbabilityTheory Set Nat
open scoped Topology
namespace Fujii.Landau

private lemma integrable_of_taylor {μ : Measure ℝ} {X : ℝ → ℝ} (hX : Measurable X)
    {z σ : ℝ} (hz : z ∈ interior (integrableExpSet X μ)) {g : ℂ → ℂ}
    (heq : g =ᶠ[𝓝 (z : ℂ)] complexMGF X μ)
    (hTaylor : Summable fun k : ℕ ↦ (k ! : ℂ)⁻¹ • (σ - z : ℂ)^k • iteratedDeriv k g z) :
    σ ∈ integrableExpSet X μ := by
  let term (k : ℕ) (y : ℝ) := ((σ-z)*X y)^(2*k) / ((2*k)! : ℝ) * Real.exp (z*X y)
  have hpos k y : 0 ≤ term k y := by
    dsimp [term]; positivity [Even.pow_nonneg (even_two_mul k) ((σ-z)*X y)]
  have he k : term k = fun y ↦ (((2*k)! : ℝ))⁻¹ * ((σ-z)^(2*k) * (X y^(2*k) * Real.exp (z*X y))) := by
    ext y; dsimp [term]; rw [mul_pow]; ring
  have hi k : Integrable (term k) μ := he k ▸
    ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet hz (2*k)).const_mul _).const_mul _
  let coeff (k : ℕ) := (((2*k)! : ℂ)⁻¹ • (σ-z : ℂ)^(2*k) • iteratedDeriv (2*k) g z).re
  have hs : Summable coeff := (hasSum_re (hTaylor.comp_injective
    (show Function.Injective (fun k : ℕ ↦ 2*k) from fun i j h ↦ by change 2*i = 2*j at h; omega)).hasSum).summable
  have hcoeff k : coeff k = ∫ y, term k y ∂μ := by
    simp_rw [coeff, heq.iteratedDeriv_eq, iteratedDeriv_complexMGF (z := z) hz,
      he k, integral_const_mul, smul_eq_mul, ← ofReal_natCast]
    norm_cast
  have hlin k : ∫⁻ y, ‖term k y‖ₑ ∂μ = ENNReal.ofReal (coeff k) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi k), hcoeff]
    simp only [Real.norm_of_nonneg (hpos k _)]
  have hsum : Integrable (fun y ↦ ∑' k, term k y) μ := by
    refine ⟨(Measurable.tsum fun k ↦ by dsimp [term]; fun_prop).aestronglyMeasurable, ?_⟩
    calc
      ∫⁻ y, ‖∑' k, term k y‖ₑ ∂μ ≤ ∫⁻ y, ∑' k, ‖term k y‖ₑ ∂μ := lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' k, ENNReal.ofReal (coeff k) := by
        rw [lintegral_tsum (fun k ↦ (hi k).aestronglyMeasurable.eNorm), tsum_congr hlin]
      _ < ⊤ := hs.tsum_ofReal_lt_top
  apply (hsum.const_mul (2 : ℝ)).mono' (by fun_prop)
  filter_upwards with y
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  simp_rw [term, tsum_mul_right, ← Real.cosh_eq_tsum, Real.cosh_eq]
  have h := Real.exp_pos (-((σ-z)*X y))
  rw [show σ*X y = (σ-z)*X y + z*X y by ring, Real.exp_add]
  nlinarith [mul_nonneg h.le (Real.exp_pos (z*X y)).le]



theorem extend_past_abscissa {μ : Measure ℝ} {X : ℝ → ℝ} (hX : Measurable X)
    {a : ℝ} (ha : Ioi a ⊆ interior (integrableExpSet X μ)) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g a)
    (heq : ∀ᶠ x : ℝ in 𝓝[>] a, g =ᶠ[𝓝 (x : ℂ)] complexMGF X μ) :
    ∃ b < a, Ioi b ⊆ integrableExpSet X μ := by
  obtain ⟨ε, hε, hgBall⟩ := hg.exists_ball_analyticOnNhd
  obtain ⟨z, hgz, haz, hz⟩ := (heq.and (Ioo_mem_nhdsGT (by linarith : a < a+ε/2))).exists
  refine ⟨z-ε/2, by linarith, fun σ (hσ : z-ε/2 < σ) ↦ ?_⟩
  by_cases h : a < σ
  · exact interior_subset (ha h)
  have hz' : dist (z : ℂ) a < ε/2 := by rw [isometry_ofReal.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr haz)]; linarith
  have hσ' : dist (σ : ℂ) z < ε/2 := by rw [isometry_ofReal.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith : σ-z ≤ 0)]; linarith
  exact integrable_of_taylor hX (ha haz) hgz (hasSum_taylorSeries_on_ball
    (hgBall.mono (ball_half_subset _ hz')).differentiableOn (mem_ball.2 hσ')).summable

end Fujii.Landau
