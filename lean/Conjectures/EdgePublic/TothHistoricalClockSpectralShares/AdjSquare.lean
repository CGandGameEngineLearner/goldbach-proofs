import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjBasic

noncomputable section
namespace HC10.Adj
open MeasureTheory Filter Topology Finset
open scoped Classical
variable {A : Type} [MeasurableSpace A] {m : ℕ} (μ : Fin m → Measure A)
  [∀ j, IsProbabilityMeasure (μ j)] {F G : Vec m A → ℝ} {e : A}
  (u : Fin m → ℝ) (D : ℝ)


lemma weighted {f : Fin m → Vec m A → ℝ} (hf : ∀ j, Bd (f j)) (hg : Bd G) :
    (∫ x, W u D f x * G x ∂Measure.pi μ) = ∑ j, (u j/D) * ∫ x, f j x * G x ∂Measure.pi μ := by
  simp only [W, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => ((hf j).mul hg).it _ |>.const_mul _)]
  simp only [integral_const_mul]

lemma wdual (he : MeasurableSet ({e} : Set A)) (hf : Bd F) (hg : Bd G) :
    (∫ x, W u D (dn μ e F) x * G x ∂Measure.pi μ) =
      ∫ x, W u D (up μ e G) x * F x ∂Measure.pi μ := by
  rw [weighted μ u D (dn_bd μ he hf) hg,weighted μ u D (up_bd μ he hg) hf]
  apply sum_congr rfl
  intro j _
  rw [dual μ he hf hg]
  exact congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _))

lemma offdiag (he : MeasurableSet ({e} : Set A)) (hf : Bd F) {i j : Fin m} (h : i ≠ j) :
    (∫ x, dn μ e F i x * dn μ e F j x ∂Measure.pi μ) = ∫ x, up μ e F i x * up μ e F j x ∂Measure.pi μ := by
  rw [dual μ he hf (dn_bd μ he hf j),commute μ he hf h]
  calc
    _ = ∫ x, dn μ e (up μ e F i) j x * F x ∂Measure.pi μ :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    _ = _ := dual μ he (up_bd μ he hf i) hf j

lemma flag_int (he : MeasurableSet ({e} : Set A)) (j : Fin m) :
    (∫ x, mark e j x ∂Measure.pi μ) = occ μ e j :=
  integral_comp_eval (μ:=μ) (i:=j) (f:=flag e) (flag_bd he).meas.aestronglyMeasurable

lemma W_square {f : Fin m → Vec m A → ℝ} (hf : ∀ j, Bd (f j)) :
    (∫ x, (W u D f x)^2 ∂Measure.pi μ) =
      ∑ i, (u i/D) * ∑ j, (u j/D) * ∫ x, f j x * f i x ∂Measure.pi μ := by
  simp only [sq]
  rw [weighted μ u D hf (W_bd u D hf)]
  apply sum_congr rfl
  intro j _
  rw [← weighted μ u D hf (hf j)]
  exact congrArg (_ * ·) (integral_congr_ae (ae_of_all _ fun x => mul_comm _ _))

lemma dn_diag (he : MeasurableSet ({e} : Set A)) (hf : Bd F) (bf : ∀ x, |F x| ≤ 1) (j : Fin m) :
    (∫ x, dn μ e F j x * dn μ e F j x ∂Measure.pi μ) ≤ occ μ e j := by
  rw [← flag_int μ he j]
  have h := dn_bd μ he hf j
  refine integral_mono ((h.mul h).it _) ((mark_bd he j).it _) fun x => ?_
  have hb : |av μ j F x| ≤ 1 := by rw [Sp.ap μ j hf.meas]; exact Sp.bp μ _ bf _
  unfold dn mark flag
  split
  · simp
  · simp only [one_mul]
    nlinarith [sq_abs (av μ j F x),abs_nonneg (av μ j F x)]

lemma diag (he : MeasurableSet ({e} : Set A)) (hf : Bd F) (bf : ∀ x, |F x| ≤ 1)
    {M : ℝ} (hp : 0 < D) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ M) (ho : ∑ j, occ μ e j ≤ D) :
    (∫ x, W u D (dn μ e F) x ^ 2 ∂Measure.pi μ) ≤ (∫ x, W u D (up μ e F) x ^ 2 ∂Measure.pi μ) + M^2/D := by
  rw [W_square μ u D (dn_bd μ he hf),W_square μ u D (up_bd μ he hf)]
  have hrem : (∑ i, (M/D)^2 * occ μ e i) ≤ M^2 / D := by
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left ho (sq_nonneg _)).trans_eq ?_
    field_simp
  refine le_trans ?_ (add_le_add le_rfl hrem)
  rw [← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _
    (fun j => u j / D * ∫ x, up μ e F j x * up μ e F i x ∂Measure.pi μ) (mem_univ i)]
  have heq : (∑ j ∈ univ.erase i, (u j/D) * ∫ x, dn μ e F j x * dn μ e F i x ∂Measure.pi μ) =
      ∑ j ∈ univ.erase i, (u j/D) * ∫ x, up μ e F j x * up μ e F i x ∂Measure.pi μ :=
    sum_congr rfl fun j hj => by rw [offdiag μ he hf (mem_erase.mp hj).1]
  rw [heq,mul_add,mul_add,add_right_comm _ _ ((M/D)^2*_)]
  apply add_le_add_left
  have hnn : 0 ≤ ∫ x, up μ e F i x * up μ e F i x ∂Measure.pi μ :=
    integral_nonneg fun _ => mul_self_nonneg _
  rw [← mul_assoc,← sq,← mul_assoc (u i/D),← sq]
  exact (mul_le_mul (pow_le_pow_left₀ (div_nonneg (hu i).1 hp.le)
    (div_le_div_of_nonneg_right (hu i).2 hp.le) 2) (dn_diag μ he hf bf i)
    (integral_nonneg fun _ => mul_self_nonneg _) (sq_nonneg _)).trans
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hnn))
end HC10.Adj
end
