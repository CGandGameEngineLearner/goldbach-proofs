module

public import EHP.CircleToLineDifferenceLimit

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate

namespace EHP

theorem power_affine_line_truncation_length (n : ℕ) (hn : 0 < n)
    (u : ℂ) (hu : ‖u‖ = 1) (R : ℝ) (hR : 0 ≤ R) :
    μH[1] (affineLineTruncation (X ^ n) 0 u R) = ENNReal.ofReal (2 * n * R) := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  let S := (fun z : ℂ => z ^ n) ⁻¹' (ofReal '' Icc (-(R ^ n)) (R ^ n))
  have he : affineLineTruncation (X ^ n) 0 u R = (fun z : ℂ => v * z) '' S := by
    ext z
    simp only [affineLineTruncation, natDegree_X_pow, mem_preimage, mem_image,
      zero_add, eval_pow, eval_X]
    constructor
    · rintro ⟨s, hs, he⟩
      refine ⟨v⁻¹ * z, ?_, by simp only [← mul_assoc, mul_inv_cancel₀ hv0, one_mul]⟩
      refine ⟨s, hs, ?_⟩
      dsimp only
      rw [mul_pow, inv_pow, hv, ← he]
      simp only [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    · rintro ⟨w, hw, rfl⟩
      rcases hw with ⟨s, hs, he⟩
      dsimp only at he
      exact ⟨s, hs, by rw [mul_pow, hv, ← he]⟩
  have hi : Isometry (fun z : ℂ => v * z) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
  rw [he, hi.hausdorffMeasure_image (Or.inl (by norm_num))]
  exact power_line_truncation_length n hn R hR

theorem affineLineDeficit_power (n : ℕ) (hn : 0 < n) (u : ℂ) (hu : ‖u‖ = 1) :
    affineLineDeficit (X ^ n) 0 u = 0 := by
  have H := tendsto_affineLineDeficit (X ^ n) (monic_X_pow n)
    (by simpa only [natDegree_X_pow] using hn) 0 u hu
  have he : (fun R : ℝ => 2 * (X ^ n : ℂ[X]).natDegree * R -
      (μH[1] (affineLineTruncation (X ^ n) 0 u R)).toReal) =ᶠ[atTop] fun _ => 0 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [power_affine_line_truncation_length n hn u hu R hR,
      ENNReal.toReal_ofReal (by positivity), natDegree_X_pow, sub_self]
  exact tendsto_nhds_unique H (tendsto_congr' he |>.mpr tendsto_const_nhds)

/-- The line deficit is the full limiting difference from the power
model. The target cutoff has been completely removed. -/
theorem tendsto_circle_inverse_model_difference
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hcenter : ∀ k, IsCentered (P k))
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (A : ℕ → ℂ) (a : ℂ) (hA : ∀ k, ‖A k‖ = 1) (ha : ‖a‖ = 1)
    (haT : Tendsto A atTop (𝓝 a))
    (T : ℕ → ℝ) (hT : ∀ k, T k ≠ 0) (hTlim : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun k =>
      (μH[1] ((fun z : ℂ => z ^ p.natDegree) ⁻¹' circleThroughZero (A k) (T k))).toReal -
      (μH[1] ((P k).eval ⁻¹' circleThroughZero (A k) (T k))).toReal) atTop
        (𝓝 (affineLineDeficit p 0 (conj a))) := by
  have hnp : 0 < p.natDegree := by omega
  have hqcenter : IsCentered (X ^ p.natDegree : ℂ[X]) := by
    simp only [IsCentered, natDegree_X_pow, coeff_X_pow,
      ite_eq_right (show p.natDegree - 1 ≠ p.natDegree by omega)]
  have H := tendsto_circle_inverse_length_difference P p (X ^ p.natDegree) hp
    (monic_X_pow _) hn (natDegree_X_pow _) hP hd hcenter hqcenter hc A a hA ha haT T hT hTlim
  simpa only [eval_pow, eval_X, affineLineDeficit_power p.natDegree hnp (conj a)
    (by simpa using ha), sub_zero] using H

end EHP
