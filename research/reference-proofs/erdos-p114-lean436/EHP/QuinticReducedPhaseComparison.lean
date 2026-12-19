module

public import EHP.QuinticReducedLineComparison
public import EHP.QuinticMeshComparison

@[expose] public section
noncomputable section
open Polynomial Set
open scoped ENNReal

namespace EHP

/-- Once the first coefficient reaches 13/9, the paired-slice bound alone
exceeds the phase area needed for the line deficit 9/10. -/
theorem quintic_reduced_area_large_first (α β f : ℝ) (hf : 13/9 ≤ f) :
    ENNReal.ofReal (36/17) < quinticPhaseArea α β f 1 := by
  have hp : 0 < f := by linarith only [hf]
  have h : 36/17 ≤ Real.sqrt f*(17623/10000) := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow, Real.sq_sqrt hp.le]
    linarith only [hf]
  exact (ENNReal.ofReal_le_ofReal h).trans_lt (quintic_phase_area_sqrt_minimum α β f 1 hp)

private theorem quintic_scaled_phase_area (α β f g : ℝ) (hf : 0≤f) (hg : 0≤g) (hp : 0<f+g)
    (hB : ∀ a b q : ℝ, 0≤q → ENNReal.ofReal (36/17) < quinticPhaseArea a b q 1) :
    ENNReal.ofReal ((72/85)*max (7/4*Real.sqrt f) (5/2*g^(1/3:ℝ))) <
      quinticPhaseArea α β f g := by
  let b := g^(1/3:ℝ)
  have hb : 0 ≤ b := Real.rpow_nonneg hg _
  have hb₃ : b^3 = g := by
    dsimp [b]
    rw [←Real.rpow_natCast _ 3, ←Real.rpow_mul hg]
    norm_num
  by_cases h : 5/2*b ≤ 7/4*Real.sqrt f
  · have hfpos : 0 < f := by
      by_contra! hz
      have hf₀ := le_antisymm hz hf
      rw [hf₀, Real.sqrt_zero, mul_zero] at h
      have hb₀ : b=0 := by linarith only [h,hb]
      rw [hb₀, zero_pow (by decide : 3 ≠ 0)] at hb₃
      linarith only [hp,hf₀,hb₃]
    rw [max_eq_left h]
    exact (ENNReal.ofReal_le_ofReal (by
      linarith only [Real.sqrt_nonneg f] :
        (72/85:ℝ)*(7/4*Real.sqrt f) ≤ Real.sqrt f*(17623/10000))).trans_lt
      (quintic_phase_area_sqrt_minimum α β f g hfpos)
  · have hbpos : 0 < b := by linarith only [lt_of_not_ge h, Real.sqrt_nonneg f]
    let q := f/b^2
    have hq : 0 ≤ q := div_nonneg hf (sq_nonneg b)
    have he := quintic_phase_area_scale α β q 1 b hbpos
    have hqf : b^2*q=f := by dsimp [q]; field_simp
    rw [hqf, mul_one, hb₃] at he
    rw [max_eq_right (le_of_not_ge h), he, show (72/85:ℝ)*(5/2*b)=b*(36/17) by ring,
      ENNReal.ofReal_mul hb]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hbpos).ne' ENNReal.ofReal_ne_top
      (hB α β q hq)

theorem quintic_comparison_and_equality_of_reduced_area
    (area : ∀ a ∈ Icc (0:ℝ) (Real.pi/2), ∀ b ∈ Icc (0:ℝ) Real.pi,
      ∀ q ∈ Ioo (1/2:ℝ) (13/9), ENNReal.ofReal (36/17) < quinticPhaseArea a b q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  have hB (a b q : ℝ) (hq : 0≤q) : ENNReal.ofReal (36/17) < quinticPhaseArea a b q 1 := by
    by_cases small : q ≤ 1/2
    · exact (ENNReal.ofReal_le_ofReal (show (36/17:ℝ)≤5/2 by norm_num)).trans_lt
        (Certificates.QuinticHalf.area_small_half a b q ⟨hq, small⟩)
    by_cases large : 13/9 ≤ q
    · exact quintic_reduced_area_large_first a b q large
    obtain ⟨α, hα, β, hβ, h⟩ := quintic_phase_representative a b
    rw [h]
    exact area α hα β hβ q ⟨lt_of_not_ge small, lt_of_not_ge large⟩
  apply quintic_comparison_and_equality_of_reduced_line _ p hp hd
  have hscale : (72/85:ℝ)*(17/16)=9/10 := by norm_num
  rw [←hscale]
  apply quintic_line_of_scaled_shape_deficit _ (by norm_num) quintic_shape_bound
  intro q hq hdq hc w e he hpos
  have hh := cubic_phase_area_bound q hq (by omega) hc w e he
  simp only [hdq,show (5:ℕ)-2=3 by decide,show (5:ℕ)-3=2 by decide,
    show (5:ℕ).choose 2=10 by decide,show (5:ℕ).choose 3=10 by decide] at hh
  norm_num only [Nat.cast_ofNat] at hh
  let A : ℂ := 3*q.coeff 3/10
  let B : ℂ := q.coeff 2/10
  let α := 5*(A.arg/2)-e.arg
  let β := B.arg-3*(A.arg/2)
  change quinticPhaseArea α β ‖A‖ ‖B‖ ≤ ENNReal.ofReal (affineLineDeficit q w e) at hh
  have hlt := (quintic_scaled_phase_area α β ‖A‖ ‖B‖ (norm_nonneg _) (norm_nonneg _) hpos hB).trans_le hh
  by_contra! hn
  exact hlt.not_ge (ENNReal.ofReal_le_ofReal hn)

/-- The open interval excludes the collision at which the older sample
criterion was most restrictive. Each individual positive-sample predicate
is evaluated at the same midpoints as in the general quadrature theorem. -/
theorem quintic_comparison_and_equality_of_reduced_midpoint_counts
    (counts : ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ∀ β ∈ Icc (0:ℝ) Real.pi,
      ∀ q ∈ Ioo (1/2:ℝ) (13/9), 25992 ≤ quinticMidpointCount α β q 1)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree=5) :
    length p ≤ length (model 5) ∧ (length p = length (model 5) ↔ IsExtremalForm 5 p) := by
  apply quintic_comparison_and_equality_of_reduced_area _ p hp hd
  intro α hα β hβ q hq
  apply quintic_area_of_positive_midpoints α β q 1 (36/17) 22088 (by norm_num) _ (counts α hα β hβ q hq)
  push_cast
  linarith only [Real.pi_gt_d6]

end EHP
