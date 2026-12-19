module

public import EHP.SliceMissingOpen
public import EHP.Certificates.RectangleArea
public import Mathlib.Algebra.Polynomial.EraseLead

@[expose] public section

noncomputable section

open Polynomial Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace EHP

theorem exists_highest_nonconstant_lower_coefficient (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hnot : p ≠ X ^ p.natDegree + C (p.coeff 0)) :
    ∃ m : ℕ, 0 < m ∧ m + 2 ≤ p.natDegree ∧ p.coeff m ≠ 0 ∧
      ∀ j, m < j → j < p.natDegree → p.coeff j = 0 := by
  have hnext : p.nextCoeff = 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega)]
    exact hcenter
  have hd := natDegree_eraseLead_le_of_nextCoeff_eq_zero hnext
  have hm : 0 < p.eraseLead.natDegree := by
    by_contra h
    have hz : p.eraseLead.natDegree = 0 := by omega
    have he : p.eraseLead = C (p.coeff 0) := by
      rw [eq_C_of_natDegree_eq_zero hz, eraseLead_coeff_of_ne 0 (by omega)]
    have H := eraseLead_add_C_mul_X_pow p
    rw [he, hp.leadingCoeff, map_one, one_mul] at H
    exact hnot (by simpa only [add_comm] using H.symm)
  refine ⟨p.eraseLead.natDegree, hm, by omega, ?_, ?_⟩
  · have H := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hm)
    rwa [leadingCoeff, eraseLead_coeff_of_ne _ (by omega)] at H
  · intro j hj hjn
    rw [← eraseLead_coeff_of_ne j hjn.ne]
    exact coeff_eq_zero_of_natDegree_lt hj

theorem lineDeficit_pos_of_open_missing_intersections (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p)
    (θ₀ : ℝ) (hθ₀ : θ₀ ∈ Ioo 0 Real.pi)
    (hopen : ∀ᶠ t : ℝ × ℝ in 𝓝 (θ₀, 0),
      realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2 ≠ 0 ∧
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).roots.toFinset.card
        ≤ p.natDegree - 1) : 0 < lineDeficit p := by
  classical
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp
    (show {t : ℝ × ℝ | realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2 ≠ 0 ∧
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).roots.toFinset.card
        ≤ p.natDegree - 1} ∈ (𝓝 θ₀) ×ˢ (𝓝 (0 : ℝ)) by
      simpa only [← nhds_prod_eq, Filter.Eventually] using! hopen)
  obtain ⟨a, b, hab, hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨c, d, hcd, hJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  let a' := max a 0
  let b' := min b Real.pi
  have hab' : a' < b' := by
    dsimp [a', b']
    exact max_lt_iff.mpr ⟨lt_min (hab.1.trans hab.2) (hab.1.trans hθ₀.2),
      lt_min (hθ₀.1.trans hab.2) Real.pi_pos⟩
  have harea : 0 < ENNReal.ofReal (b' - a') * ENNReal.ofReal (d - c) := by
    rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hab'.le)]
    exact ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hab')
      (sub_pos.mpr (hcd.1.trans hcd.2)))
  have hbound := lineDeficit_ge_intersection_bound p hp hn hcenter
    (fun θ h => (1 / 2 : ℝ≥0∞) * sliceRectangleIndicator a' b' c d θ h) (by
      apply Filter.Eventually.of_forall
      intro θ h
      by_cases ht : θ ∈ Ioo a' b'
      · by_cases hh : h ∈ Ioo c d
        · have hu : θ ∈ U := hI ⟨lt_of_le_of_lt (le_max_left _ _) ht.1,
            lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
          have Hv := hUV (show (θ, h) ∈ U ×ˢ V from ⟨hu, hJ hh⟩)
          simp only [mem_ofPred_eq] at Hv
          rw [polynomial_intersection_count_eq_root_card p θ h Hv.1]
          simp only [sliceRectangleIndicator, ite_eq_left ht, ite_eq_left hh, mul_one]
          rw [one_div, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
          apply ENNReal.le_sub_of_add_le_left (by simp)
          have Hc : ((realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card : ℝ≥0∞)
              + 1 ≤ (p.natDegree : ℝ≥0∞) := by
            exact_mod_cast (show (realSlice p (Complex.exp ((θ : ℂ) * Complex.I)) h).roots.toFinset.card + 1
                ≤ p.natDegree by omega)
          exact Hc
        · simp [sliceRectangleIndicator, ht, hh]
      · simp [sliceRectangleIndicator, ht])
  have hi : (∫⁻ θ in Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      (1 / 2 : ℝ≥0∞) * sliceRectangleIndicator a' b' c d θ h) =
      (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (b' - a') * ENNReal.ofReal (d - c)) := by
    simp_rw [lintegral_const_mul' _ _ (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤)]
    rw [lintegral_sliceRectangleIndicator a' b' c d (le_max_right _ _) (min_le_right _ _)]
  rw [hi] at hbound
  have hpositive : (0 : ℝ≥0∞) < (1 / 2) *
      (ENNReal.ofReal (b' - a') * ENNReal.ofReal (d - c)) := by
    apply pos_iff_ne_zero.mpr
    exact mul_ne_zero (by norm_num) harea.ne'
  exact ENNReal.ofReal_pos.mp (hpositive.trans_le hbound)

/-- Every centered monic polynomial with a nonconstant lower term has a
strictly positive geometric line deficit. -/
theorem lineDeficit_pos_of_not_power_plus_constant (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree) (hcenter : IsCentered p)
    (hnot : p ≠ X ^ p.natDegree + C (p.coeff 0)) : 0 < lineDeficit p := by
  obtain ⟨m, hm, hmn, ha, hgap⟩ :=
    exists_highest_nonconstant_lower_coefficient p hp hn hcenter hnot
  obtain ⟨θ, hθ, hopen⟩ :=
    exists_open_missing_intersections_of_coefficient p hp m hm hmn ha hgap
  exact lineDeficit_pos_of_open_missing_intersections p hp (by omega) hcenter θ hθ hopen

end EHP
