module

public import EHP.SmallCurvatureComparison
public import EHP.CriticalCircleNormalization

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate

namespace EHP

/-- For a fixed degree, a sufficiently small cluster containing a unit
critical value gives strict comparison unless the polynomial is a power
plus that value. The cluster radius is qualitative. -/
theorem exists_critical_cluster_strict_comparison (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → IsCentered p →
      ∀ v : ℂ, v ∈ criticalValues p → ‖v‖ = 1 →
      diam (criticalValues p) < δ → p ≠ X ^ n + C v →
      length p < length (model n) := by
  obtain ⟨ε, hε, hg⟩ := exists_critical_value_lower_bound n hn
  obtain ⟨t₀, ht₀, hsmall⟩ := exists_small_curvature_comparison n hn
  refine ⟨ε * t₀, mul_pos hε ht₀, ?_⟩
  intro p hp hd hcenter v hcv hv hdiam hnot
  let q := p - C v
  have hq : q.Monic := monic_sub_C_of_positive_degree p hp (by omega) v
  have hdq : q.natDegree = n := (natDegree_sub_C (p := p) (a := v)).trans hd
  let a := Polynomial.toFn n q
  have heqa : monicFromCoefficients n a = q := by
    have H := monicFromCoefficients_toFn q hq
    rw [hdq] at H
    exact H
  have headd : monicFromCoefficients n a + C v = p := by rw [heqa]; exact sub_add_cancel _ _
  have ha0 : a ≠ 0 := by
    intro hz
    have H := headd
    rw [hz, (monicFromCoefficients_eq_power_iff n 0).mpr rfl] at H
    exact hnot H.symm
  have hca : IsCentered (monicFromCoefficients n a) := by
    rw [heqa]
    exact isCentered_sub_C p (by omega) hcenter v
  have hza : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a) := by
    rw [heqa]
    exact sub_critical_value_has_zero p v hcv
  obtain ⟨s, hs, hunit⟩ := exists_positive_unit_coefficient_scale n a ha0
  let b := scaledCoefficients n s a
  have hcb : IsCentered (monicFromCoefficients n b) :=
    scaledCoefficients_centered n (by omega) s a hca
  have hzb : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n b) :=
    scaled_coefficients_preserves_critical_zero n a s hs.ne' hza
  have hqbound : ∀ ζ, IsCriticalPoint (monicFromCoefficients n a) ζ →
      ‖(monicFromCoefficients n a).eval ζ‖ ≤ diam (criticalValues p) := by
    rw [heqa]
    exact sub_critical_value_bound p (by omega) v hcv
  obtain ⟨ζ, hζ, hval⟩ := hg b hcb hunit
  have hbval := scaledCoefficients_critical_bound n s hs a (diam (criticalValues p))
    hqbound ζ hζ
  have hgap : ε < s ^ n * diam (criticalValues p) := hval.trans_le hbval
  have hsn : 0 < s ^ n := pow_pos hs n
  have hcurv : (s ^ n)⁻¹ < t₀ := by
    rw [inv_eq_one_div, div_lt_iff₀ hsn]
    have H := mul_lt_mul_of_pos_left hdiam hsn
    have H' : ε * 1 < ε * (t₀ * s ^ n) := by nlinarith [H, hgap]
    nlinarith
  have H := hsmall b hcb hunit hzb (-I * conj v) (critical_circle_direction_norm v hv)
    (s ^ n)⁻¹ (inv_pos.mpr hsn) hcurv
  rw [scaled_coefficients_circle_length n a s hs v hv,
    scaled_power_circle_length n (by omega) s hs v hv, headd] at H
  by_contra h
  exact (not_le_of_gt H) (mul_le_mul_of_nonneg_left (le_of_not_gt h) (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal s))

theorem exists_critical_cluster_comparison (n : ℕ) (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℂ[X], p.Monic → p.natDegree = n → IsCentered p →
      ∀ v : ℂ, v ∈ criticalValues p → ‖v‖ = 1 → diam (criticalValues p) < δ →
      length p ≤ length (model n) ∧
        (length p = length (model n) ↔ p = X ^ n + C v) := by
  obtain ⟨δ, hδ, hstrict⟩ := exists_critical_cluster_strict_comparison n hn
  refine ⟨δ, hδ, ?_⟩
  intro p hp hd hc v hcv hv hdiam
  by_cases he : p = X ^ n + C v
  · have hl : length p = length (model n) := by
      rw [he]
      simpa only [extremalPolynomial, map_zero, sub_zero, map_neg, sub_neg_eq_add] using
        length_extremalPolynomial n (by omega) 0 (-v) (by simpa only [norm_neg] using hv)
    exact ⟨hl.le, ⟨fun _ => he, fun _ => hl⟩⟩
  · have hlt := hstrict p hp hd hc v hcv hv hdiam he
    exact ⟨hlt.le, ⟨fun h => (hlt.ne h).elim, fun h => (he h).elim⟩⟩

end EHP
