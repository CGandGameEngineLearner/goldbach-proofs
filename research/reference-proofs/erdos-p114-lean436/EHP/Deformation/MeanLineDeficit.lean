module

public import EHP.CircleLogMean
public import EHP.Deformation.BoundaryCriticalImage

@[expose] public section

noncomputable section

open Polynomial Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace EHP

/-- The mean line deficit retains the whole average of the change in separation
of a chosen pair of distinct critical values. -/
theorem mean_boundary_deficit_with_pair_kernel (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (hL : 0 ≤ L)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree = n → IsCentered p →
      (∃ v₁ ∈ criticalValues p, ∃ v₂ ∈ criticalValues p, v₁ ≠ v₂) →
      ∀ w₀ u : ℂ, ‖u‖ = 1 →
        criticalValues p ⊆ range (fun t : ℝ => w₀ + u * (t : ℂ)) →
        L * (Metric.diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹ ≤ affineLineDeficit p w₀ u)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (v₁ v₂ : ℂ) (hv₁ : v₁ ∈ criticalValues (F 0)) (hv₂ : v₂ ∈ criticalValues (F 0))
    (hne : v₁ ≠ v₂) :
    ENNReal.ofReal (L * (‖v₁-v₂‖/2)^(n:ℝ)⁻¹) *
      (∫⁻ ξ : ℂ, ENNReal.ofReal ((‖1-ξ*v₁‖*‖1-ξ*v₂‖)^(-(n:ℝ)⁻¹)) ∂unitCircleProbability) ≤
      ∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 ≤ (n : ℝ)⁻¹ := (inv_pos.mpr hnpos).le
  have hg : 0 < ‖v₁ - v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let C : ℝ := L * (‖v₁ - v₂‖ / 2) ^ (n : ℝ)⁻¹
  let K : ℂ → ℝ := fun ξ =>
    (‖1 - ξ * v₁‖ * ‖1 - ξ * v₂‖) ^ (-(n : ℝ)⁻¹)
  have hC : 0 ≤ C := mul_nonneg hL (Real.rpow_nonneg (by positivity) _)
  have hK : Measurable (fun ξ => ENNReal.ofReal (K ξ)) := by
    dsimp only [K]
    fun_prop
  have hpoint : ∀ᵐ ξ ∂unitCircleProbability,
      ENNReal.ofReal C * ENNReal.ofReal (K ξ) ≤ boundaryLineDeficit n F ξ := by
    have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
    filter_upwards [ae_unitCircle_pole_free (F 0) (by rw [(hF 0 h0).2.1]; omega) hcv] with ξ hξ
    have hpole : ∀ v ∈ criticalValues (F 0), 1 - ξ * v ≠ 0 := by
      rintro v ⟨ζ, hζ, rfl⟩
      exact hξ.2 ζ hζ
    have hdpos : 0 < ‖1 - ξ * v₁‖ * ‖1 - ξ * v₂‖ :=
      mul_pos (norm_pos_iff.mpr (hpole v₁ hv₁)) (norm_pos_iff.mpr (hpole v₂ hv₂))
    obtain ⟨p, hp, hd, hc, him, hpl, hdef⟩ :=
      boundary_deficit_with_critical_image n hn F hF hder hcv ξ hξ.1 hξ.2
    have hmem₁ : mobius ξ v₁ ∈ criticalValues p := by rw [him]; exact mem_image_of_mem _ hv₁
    have hmem₂ : mobius ξ v₂ ∈ criticalValues p := by rw [him]; exact mem_image_of_mem _ hv₂
    have hneq : mobius ξ v₁ ≠ mobius ξ v₂ := by
      apply sub_ne_zero.mp
      apply norm_pos_iff.mp
      rw [norm_mobius_sub ξ v₁ v₂ (hpole v₁ hv₁) (hpole v₂ hv₂)]
      exact div_pos hg hdpos
    have hb := hline p hp hd hc ⟨_, hmem₁, _, hmem₂, hneq⟩
      (-conj ξ / 2) (conj (I * ξ)) (by simp only [norm_conj, norm_mul, norm_I, one_mul, hξ.1]) hpl
    have hdistance : ‖mobius ξ v₁ - mobius ξ v₂‖ ≤ Metric.diam (criticalValues p) := by
      simpa only [dist_eq_norm] using dist_le_diam_of_mem
        (criticalValues_finite p (by rw [hd]; omega)).isCompact.isBounded hmem₁ hmem₂
    have hrpow : (‖mobius ξ v₁ - mobius ξ v₂‖ / 2) ^ (n : ℝ)⁻¹ ≤
        (Metric.diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (by norm_num))
      (div_le_div_of_nonneg_right hdistance (by norm_num)) hx
    have hscale : (‖mobius ξ v₁ - mobius ξ v₂‖ / 2) ^ (n : ℝ)⁻¹ =
        (‖v₁ - v₂‖ / 2) ^ (n : ℝ)⁻¹ * K ξ := by
      rw [norm_mobius_sub ξ v₁ v₂ (hpole v₁ hv₁) (hpole v₂ hv₂)]
      rw [show ‖v₁ - v₂‖ / (‖1 - ξ * v₁‖ * ‖1 - ξ * v₂‖) / 2 =
        (‖v₁ - v₂‖ / 2) / (‖1 - ξ * v₁‖ * ‖1 - ξ * v₂‖) by ring]
      dsimp only [K]
      rw [Real.div_rpow (by positivity) hdpos.le, Real.rpow_neg hdpos.le]
      rfl
    have hbound := (mul_le_mul_of_nonneg_left hrpow hL).trans hb
    rw [hscale] at hbound
    rw [hdef, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (by simpa only [C, mul_assoc] using hbound)
  calc
    ENNReal.ofReal C * (∫⁻ ξ, ENNReal.ofReal (K ξ) ∂unitCircleProbability) =
        ∫⁻ ξ, ENNReal.ofReal C * ENNReal.ofReal (K ξ) ∂unitCircleProbability :=
      (lintegral_const_mul _ hK).symm
    _ ≤ _ := lintegral_mono_ae hpoint

/-- A quantitative line estimate implies a lower bound for the average
boundary deficit. The hypothesis is explicitly the geometric line estimate;
it is not an assumption about the desired circle comparison. -/
theorem mean_boundary_deficit_of_line_bound (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (hL : 0 ≤ L)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree = n → IsCentered p →
      (∃ v₁ ∈ criticalValues p, ∃ v₂ ∈ criticalValues p, v₁ ≠ v₂) →
      ∀ w₀ u : ℂ, ‖u‖ = 1 →
        criticalValues p ⊆ range (fun t : ℝ => w₀ + u * (t : ℂ)) →
        L * (Metric.diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹ ≤ affineLineDeficit p w₀ u)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (v₁ v₂ : ℂ) (hv₁ : v₁ ∈ criticalValues (F 0)) (hv₂ : v₂ ∈ criticalValues (F 0))
    (hne : v₁ ≠ v₂) :
    ENNReal.ofReal (L * (‖v₁ - v₂‖ / 2) ^ (n : ℝ)⁻¹) ≤
      ∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability := by
  have hu : ∀ v ∈ criticalValues (F 0), ‖v‖=1 := by
    rintro v ⟨ζ,hζ,rfl⟩
    exact hcv ζ hζ
  have hb := one_le_mean_mobius_pair v₁ v₂ (hu _ hv₁) (hu _ hv₂) (n:ℝ)⁻¹
  have h := mean_boundary_deficit_with_pair_kernel n hn L hL hline F hF hder hcv
    v₁ v₂ hv₁ hv₂ hne
  exact (by simpa only [mul_one] using mul_le_mul' (le_refl
    (ENNReal.ofReal (L*(‖v₁-v₂‖/2)^(n:ℝ)⁻¹))) hb :
      ENNReal.ofReal (L*(‖v₁-v₂‖/2)^(n:ℝ)⁻¹) ≤ _).trans h

end EHP
