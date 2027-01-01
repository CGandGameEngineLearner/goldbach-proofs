import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjCell

noncomputable section
namespace HC10.Adj
open MeasureTheory ProbabilityTheory Filter Topology Finset Air495
open scoped Classical ENNReal
variable {A : Type} [MeasurableSpace A] {m : ℕ}

variable (ν : Measure A) [IsProbabilityMeasure ν] (D : ℝ) (q : A → Fin m)

lemma combine (hp : 0 < D) (hq : Measurable q) (u : Fin m → ℝ)
    {f : A → ℝ} (hf : Bd f) :
    (∑ j, (u j / D) * (mass ν D q j * ∫ y, f y ∂atom ν q j)) =
      ∫ y, u (q y) * f y ∂ν := by
  let g := fun j => ({x | q x = j} : Set A).indicator f
  have hm (j) : MeasurableSet {x | q x = j} := hq (measurableSet_singleton j)
  calc
    _ = ∑ j, ∫ y, u j * g j y ∂ν := by
      refine sum_congr rfl fun j _ => ?_
      unfold g
      rw [cell_int,integral_const_mul,integral_indicator (hm j),←mul_assoc,div_mul_cancel₀ _ hp.ne']
    _ = _ := by
      rw [←integral_finsetSum _ (fun j _ => ((hf.it ν).indicator (hm j)).const_mul (u j))]
      exact integral_congr_ae (ae_of_all _ fun y => by simp [Set.indicator])

lemma mass_sum (hp : 0 < D) (hq : Measurable q) : ∑ j, mass ν D q j = D := by
  have h := combine ν D q hp hq (fun _ => 1) (Bd.const 1)
  simp only [integral_const,probReal_univ,one_smul,mul_one,←mul_sum] at h
  field_simp at h
  linarith

lemma occ_mass (hp : 0 < D) (j : Fin m) :
    occ (cells ν D q) [] j ≤ mass ν D q j ∧
      mass ν D q j - occ (cells ν D q) [] j ≤ (mass ν D q j)^2 := by
  have h := mass_nonneg ν D q hp j
  unfold occ cells
  rw [pzero _ h]
  exact p_le h

lemma small_sum (hp : 0 < D) (hq : Measurable q) {δ : ℝ} (hs : ∀ j, mass ν D q j ≤ δ)
    (K : ℝ) (hK : 0 ≤ K) :
    (∑ j, (K/D) * (mass ν D q j)^2) ≤ K*δ := by
  calc
    _ ≤ ∑ j, (K/D*δ)*mass ν D q j := by
      refine sum_le_sum fun j _ => ?_
      rw [mul_assoc,sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hs j) (mass_nonneg ν D q hp j)) (div_nonneg hK hp.le)
    _ = _ := by rw [←mul_sum,mass_sum ν D q hp hq];field_simp

lemma total_diff (hp : 0 < D) (hq : Measurable q) {δ : ℝ} (hs : ∀ j, mass ν D q j ≤ δ)
    (u : Fin m → ℝ) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ M) :
    |total (cells ν D q) u D [] - ∫ y, u (q y) ∂ν| ≤ M*δ := by
  have h := combine ν D q hp hq u (Bd.const 1)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at h
  rw [←h,total,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => ?_).trans
    (small_sum ν D q hp hq hs M hM))
  rw [←mul_sub,abs_mul,abs_of_nonneg (div_nonneg (hu j).1 hp.le),abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (occ_mass ν D q hp j).1)]
  exact mul_le_mul (div_le_div_of_nonneg_right (hu j).2 hp.le)
    (occ_mass ν D q hp j).2 (sub_nonneg.mpr (occ_mass ν D q hp j).1) (div_nonneg hM hp.le)

end HC10.Adj
end
