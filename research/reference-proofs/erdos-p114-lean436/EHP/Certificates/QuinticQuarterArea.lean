module

public import EHP.Certificates.QuinticQuarterBinMeasure
public import EHP.Certificates.QuinticQuarterHeight
public import EHP.Certificates.Generated.QuinticQuarter.Cover

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace EHP.Certificates.QuinticQuarter

private def weight (i : ℕ) : ℝ≥0∞ := ENNReal.ofReal (height (units i))

private def hit (i : ℕ) (δ t : ℝ) : ℝ≥0∞ :=
  if |Real.sin (2*t+δ)| ∈ sineBin i then 1 else 0

private theorem hit_measurable (i : ℕ) (δ : ℝ) : Measurable (hit i δ) := by
  have h : Continuous (fun t : ℝ => |Real.sin (2*t+δ)|) := by fun_prop
  exact Measurable.ite (measurableSet_Ioc.preimage h.measurable) measurable_const measurable_const

private theorem sum_heights_lower (α β t : ℝ) :
    (∑ i ∈ Finset.range 64, weight i * hit i (α+β) t) ≤
    quinticOppositeHeights |Real.sin (2*t+α+β)| |Real.sin (5*t+α)| |Real.cos (5*t+α)| +
    quinticOppositeHeights |Real.sin (2*t+α+β)| |Real.cos (5*t+α)| |Real.sin (5*t+α)| := by
  let r := |Real.sin (2*t+(α+β))|
  have hr : r ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,Real.abs_sin_le_one _⟩
  by_cases he : ∃ i ∈ Finset.range 64, r ∈ sineBin i
  · obtain ⟨i,hi,hp⟩ := he
    have hi' := Finset.mem_range.mp hi
    have H := (all_rows i hi').height_lower hi' r (5*t+α) hr (Ioc_subset_Icc_self hp)
    have hon : hit i (α+β) t = 1 := ite_eq_left hp
    rw [Finset.sum_eq_single i, hon, mul_one]
    · simpa only [r,weight,add_assoc] using H
    · intro j hj hji
      have hoff : r ∉ sineBin j := fun h => Set.disjoint_left.mp
        (bin_disjoint (Finset.mem_range.mp hj) hi' hji) h hp
      rw [show hit j (α+β) t = 0 from ite_eq_right hoff, mul_zero]
    · exact fun h => (h hi).elim
  · have zero (i : ℕ) (hi : i ∈ Finset.range 64) : weight i * hit i (α+β) t = 0 := by
      rw [show hit i (α+β) t = 0 from ite_eq_right (fun h => he ⟨i,hi,h⟩),mul_zero]
    rw [Finset.sum_eq_zero zero]
    exact bot_le

/-- The second normalized quintic phase area exceeds 5/2 throughout the
closed first-coefficient interval [0,1/4], for all real phases. -/
theorem area_small_quarter (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/4)) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1 := by
  let μ : Measure ℝ := volume.restrict (Icc (0:ℝ) (Real.pi/2))
  have hsum : (∫⁻ t, ∑ i ∈ Finset.range 64, weight i * hit i (α+β) t ∂μ) ≤
      quinticPhaseArea α β f 1 :=
    (lintegral_mono (μ:=μ) (sum_heights_lower α β)).trans (quintic_quarter_four_heights α β f hf)
  have he (i : ℕ) (hi : i ∈ Finset.range 64) :
      (∫⁻ t, weight i * hit i (α+β) t ∂μ) = weight i * ENNReal.ofReal (Real.pi/128) := by
    rw [lintegral_const_mul _ (hit_measurable i (α+β))]
    exact congrArg (weight i * ·) (bin_lintegral i (Finset.mem_range.mp hi) (α+β))
  rw [lintegral_finsetSum (μ:=μ) (f:=fun i t => weight i * hit i (α+β) t)
    (Finset.range 64) (fun i _ => measurable_const.mul (hit_measurable i (α+β))),
    Finset.sum_congr rfl he,←Finset.sum_mul] at hsum
  have htot : (∑ i ∈ Finset.range 64, (units i:ℝ)) = 52538 := by exact_mod_cast total_units
  have hw : (∑ i ∈ Finset.range 64, weight i) = ENNReal.ofReal (52538/512) := by
    simp only [weight,height]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity),←Finset.sum_div,htot]
  rw [hw,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤52538/512)] at hsum
  apply lt_of_lt_of_le _ hsum
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mpr
  linarith only [Real.pi_gt_d2]

end EHP.Certificates.QuinticQuarter
