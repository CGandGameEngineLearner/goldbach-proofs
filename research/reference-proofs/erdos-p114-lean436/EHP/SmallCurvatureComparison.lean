module

public import EHP.AffineDeficitPositive
public import EHP.CriticalValueClosed
public import EHP.CoefficientNormalization
public import EHP.CircleToLineModelLimit
public import EHP.MaximizerExistence

@[expose] public section

noncomputable section

open Polynomial Set Filter MeasureTheory Metric Complex
open scoped Topology ENNReal NNReal ComplexConjugate

namespace EHP

theorem normalized_critical_zero_diameter_pos (n : ℕ) (hn : 2 ≤ n)
    (a : Fin n → ℂ) (hc : IsCentered (monicFromCoefficients n a))
    (ha : ‖a‖ = 1) (hz : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a)) :
    0 < diam (criticalValues (monicFromCoefficients n a)) := by
  obtain ⟨ε, hε, hg⟩ := exists_critical_value_lower_bound n hn
  obtain ⟨ζ, hζ, hval⟩ := hg a hc ha
  have H := dist_le_diam_of_mem
    (criticalValues_finite (monicFromCoefficients n a)
      (by rw [monicFromCoefficients_natDegree]; omega)).isCompact.isBounded
    (show (monicFromCoefficients n a).eval ζ ∈ criticalValues (monicFromCoefficients n a)
      from ⟨ζ, hζ, rfl⟩) hz
  rw [dist_zero_right] at H
  exact hε.trans (hval.trans_le H)

/-- Uniform comparison on circles of sufficiently small curvature, for
the compact family of centered polynomials with normalized lower
coefficients and critical value zero. This is a qualitative theorem:
no numerical value of the curvature threshold is asserted. -/
theorem exists_small_curvature_comparison (n : ℕ) (hn : 2 ≤ n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) → ‖a‖ = 1 →
      (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a) →
      ∀ A : ℂ, ‖A‖ = 1 → ∀ t : ℝ, 0 < t → t < ε →
      μH[1] ((monicFromCoefficients n a).eval ⁻¹' circleThroughZero A t) <
        μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero A t) := by
  classical
  by_contra! h
  have hex (k : ℕ) : ∃ a : Fin n → ℂ,
      IsCentered (monicFromCoefficients n a) ∧ ‖a‖ = 1 ∧
      (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a) ∧
      ∃ A : ℂ, ‖A‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
        μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero A t) ≤
          μH[1] ((monicFromCoefficients n a).eval ⁻¹' circleThroughZero A t) :=
    h (1 / ((k : ℝ) + 1)) (by positivity)
  choose a hac han haz A hA t ht hts hbad using hex
  have hcompact := (isCompact_sphere (0 : Fin n → ℂ) 1).prod (isCompact_sphere (0 : ℂ) 1)
  obtain ⟨b, hb, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
    (fun k => show (a k, A k) ∈ sphere (0 : Fin n → ℂ) 1 ×ˢ sphere (0 : ℂ) 1 from
      ⟨by simpa only [mem_sphere, dist_zero_right] using han k,
       by simpa only [mem_sphere, dist_zero_right] using hA k⟩)
  have hlim₁ : Tendsto (fun k => a (φ k)) atTop (𝓝 b.1) := by
    simpa only using! (continuous_fst.tendsto b).comp hlim
  have hlim₂ : Tendsto (fun k => A (φ k)) atTop (𝓝 b.2) := by
    simpa only using! (continuous_snd.tendsto b).comp hlim
  have hcoeff (j : ℕ) : Tendsto
      (fun k => (monicFromCoefficients n (a (φ k))).coeff j) atTop
      (𝓝 ((monicFromCoefficients n b.1).coeff j)) :=
    (continuous_monicFromCoefficients_coeff n j).tendsto b.1 |>.comp hlim₁
  have hcenter : IsCentered (monicFromCoefficients n b.1) :=
    (isClosed_centered_coefficients n (by omega)).mem_of_tendsto hlim₁
      (Eventually.of_forall (fun k => hac (φ k)))
  have hnorm : ‖b.1‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hb.1
  have hzero : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n b.1) :=
    (isClosed_prescribed_critical_value n hn 0).mem_of_tendsto hlim₁
      (Eventually.of_forall (fun k => haz (φ k)))
  have hunit : ‖b.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hb.2
  have htlim : Tendsto (fun k => t (φ k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => (ht (φ k)).le) (fun k => (hts (φ k)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have hpositive := affineLineDeficit_pos_of_critical_diameter
    (monicFromCoefficients n b.1) (monicFromCoefficients_monic n b.1)
    (by rw [monicFromCoefficients_natDegree]; exact hn) hcenter
    (normalized_critical_zero_diameter_pos n hn b.1 hcenter hnorm hzero)
    0 (conj b.2) (by simpa only [norm_conj] using hunit)
  have H := tendsto_circle_inverse_model_difference
    (fun k => monicFromCoefficients n (a (φ k))) (monicFromCoefficients n b.1)
    (monicFromCoefficients_monic n b.1)
    (by rw [monicFromCoefficients_natDegree]; exact hn)
    (fun k => monicFromCoefficients_monic n (a (φ k)))
    (fun k => by simp only [monicFromCoefficients_natDegree])
    (fun k => hac (φ k)) hcoeff (fun k => A (φ k)) b.2
    (fun k => hA (φ k)) hunit hlim₂
    (fun k => t (φ k)) (fun k => (ht (φ k)).ne') htlim
  have hnonpos : affineLineDeficit (monicFromCoefficients n b.1) 0 (conj b.2) ≤ 0 := by
    apply le_of_tendsto H
    apply Eventually.of_forall
    intro k
    rw [monicFromCoefficients_natDegree]
    apply sub_nonpos.mpr
    apply ENNReal.toReal_mono
    · exact (inverse_circleThroughZero_length_lt_top
        (monicFromCoefficients n (a (φ k)))
        (by rw [monicFromCoefficients_natDegree]; omega)
        (A (φ k)) (hA (φ k)) (t (φ k)) (ht (φ k)).ne').ne
    · exact hbad (φ k)
  exact (not_le_of_gt hpositive) hnonpos

end EHP
