module

public import EHP.Deformation.TargetSetGrowth
public import EHP.Deformation.AngularTargetLength
public import EHP.Deformation.UnivalentSource

@[expose] public section

noncomputable section

open Complex Polynomial Metric Set MeasureTheory Filter
open scoped Topology ENNReal

namespace EHP

/-- An explicit growth estimate on a bounded real target interval. The
source maps are obtained from the polynomial flow, rather than assumed. -/
theorem bounded_real_target_growth (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (T r : ℝ) (hT : 1 < T) (hr : 0 < r) (hrT : r < 1 / T)
    (β : ℂ) (hβ : ‖β‖ < r) :
    μH[1] ((F β).eval ⁻¹' (mobius β '' (Complex.ofReal '' Icc (-T) T))) ≤
      μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-T) T)) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r) *
          (mobiusUniversalBound n * (1 / (2 * r)) ^ ((n : ℝ)⁻¹) /
            (1 - (n : ℝ)⁻¹))) := by
  have hT0 : 0 < T := by linarith
  obtain ⟨R, hrR, hRT⟩ := exists_between hrT
  have hR : 0 < R := hr.trans hrR
  have hR1 : R < 1 := hRT.trans (by simpa only [one_div] using (inv_lt_one₀ hT0).mpr hT)
  obtain ⟨Φ, hΦ0, hΦ, hcomp, han, hinj⟩ :=
    exists_univalent_source_flow_on_ball n hn F hF hder hcv R hR hR1
  have hsub : ball (0 : ℂ) R ⊆ ball 0 1 := ball_subset_ball hR1.le
  have hF' : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n :=
    fun t ht => ⟨(hF t (hsub ht)).1, (hF t (hsub ht)).2.1⟩
  have hder' := fun j t ht => hder j t (hsub ht)
  let K : Set ℂ := Complex.ofReal '' Icc (-T) T
  have hreal : ∀ w ∈ K, w.im = 0 := by rintro w ⟨t, ht, rfl⟩; simp
  have hK : ∀ w ∈ K, R * ‖w‖ < 1 := by
    rintro w ⟨t, ht, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc
      R * |t| ≤ R * T := mul_le_mul_of_nonneg_left (abs_le.mpr ht) hR.le
      _ < 1 := (lt_div_iff₀ hT0).mp hRT
  have hcompact : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hfinite : μH[1] ((F 0).eval ⁻¹' K) < ⊤ :=
    inverse_real_compact_length_lt_top (F 0)
      (by rw [(hF 0 (mem_ball_self zero_lt_one)).2.1]; omega) K hcompact hreal
  have H := source_target_length_growth n hn F R hR Φ hF' hder' hΦ0 hΦ hcomp han hinj
    K hK hcompact hfinite r hr hrR β hβ
  have hcircle (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
    simp only [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr]
    exact hrR.trans hR1
  have HA := averaged_moved_real_target_length_le n hn F r hr
    (fun θ => ⟨(hF _ (hcircle θ)).1, (hF _ (hcircle θ)).2.1⟩) K hreal
  have he : 0 ≤ seriesPerturbationFactor (‖β‖ / r) :=
    seriesPerturbationFactor_nonneg _ (div_nonneg (norm_nonneg _) hr.le)
  calc
    _ ≤ _ := H
    _ ≤ μH[1] ((F 0).eval ⁻¹' K) +
        ENNReal.ofReal (seriesPerturbationFactor (‖β‖ / r)) *
          ENNReal.ofReal (mobiusUniversalBound n * (1 / (2 * r)) ^ ((n : ℝ)⁻¹) /
            (1 - (n : ℝ)⁻¹)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul he]

end EHP
