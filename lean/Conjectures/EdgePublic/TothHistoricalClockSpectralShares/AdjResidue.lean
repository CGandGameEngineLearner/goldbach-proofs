import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjEstimate

noncomputable section
namespace HC10.Adj
open MeasureTheory Filter Topology Finset
open scoped Classical
variable {A : Type} [MeasurableSpace A] {m : ℕ} (μ : Fin m → Measure A)
  [∀ j, IsProbabilityMeasure (μ j)] {F G : Vec m A → ℝ} {e : A}
  (u : Fin m → ℝ) (D : ℝ)


def total (e : A) := ∑ j, (u j/D) * occ μ e j

omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma up_one (e : A) (x : Vec m A) : W u D (up μ e (fun _ => 1)) x = total μ u D e := by
  simp only [W,up,av,mark,Function.update_self,mul_one,occ,total]

omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma total_bounds (e : A) {M : ℝ} (hp : 0 < D) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ M)
    (ho : ∑ j, occ μ e j ≤ D) (hM : 0 ≤ M) : total μ u D e ∈ Set.Icc 0 M := by
  refine ⟨sum_nonneg fun j _ => mul_nonneg (div_nonneg (hu j).1 hp.le) (occ_nn μ e j),?_⟩
  refine le_trans (sum_le_sum (s:=univ) fun j _ => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hu j).2 hp.le) (occ_nn μ e j)) ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left ho (div_nonneg hM hp.le)).trans_eq (div_mul_cancel₀ M hp.ne')

lemma fluct (he : MeasurableSet ({e} : Set A)) {M : ℝ} (hp : 0 < D)
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ M) (ho : ∑ j, occ μ e j ≤ D) (hM : 0 ≤ M) :
    (∫ x, |W u D (mark e) x - total μ u D e| ∂Measure.pi μ) ≤ Real.sqrt (M^2/D) := by
  apply Real.le_sqrt_of_sq_le
  refine (mean_square _ ((W_bd u D (mark_bd he)).sub (Bd.const _))).trans ?_
  have ht := total_bounds μ u D e hp hu ho hM
  have h := cross_bound μ u D hM he (Bd.const 1) (Bd.const 1) (Bd.const 1)
    (by simp) (by simp) hp hu ho ht.1 le_rfl ht.2
  simp_rw [up_one] at h
  rw [show dn μ e (fun _ => 1) = mark (m:=m) e from by funext i x; simp [dn,av]] at h
  simpa using h

lemma gen_bd (hf : Bd F) : Bd (gen μ u D F) := by
  have h := W_bd u D (f:=fun i x => F x-av μ i F x) (fun i => hf.sub (av_bd μ hf _))
  convert h using 1
  funext x
  simp only [W,gen,sum_div,div_mul_eq_mul_div]

lemma gen_id (he : MeasurableSet ({e} : Set A)) (hf : Bd F) (x : Vec m A) :
    gen μ u D F x = (total μ u D e + W u D (mark e) x) * F x -
        W u D (up μ e F) x - W u D (dn μ e F) x +
        ∑ j, u j / D * (mark e j x * (up μ e F j x - occ μ e j * F x)) := by
  unfold gen total W
  rw [Finset.sum_div, ← sum_add_distrib, Finset.sum_mul,← sum_sub_distrib,
    ← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have h : av μ j F x - up μ e F j x = (1-occ μ e j)*F (Function.update x j e) := by
    unfold up av occ
    have hi : Bd (fun y => F (Function.update x j y)) := hf.pull (by fun_prop)
    simp only [mark,Function.update_self]
    rw [← integral_sub (hi.it _) (((flag_bd he).mul hi).it _),
      show (1:ℝ)-(∫ y, flag e y ∂μ j) = ∫ y, 1-flag e y ∂μ j from by
        rw [integral_sub (integrable_const _) ((flag_bd he).it _)]
        simp,← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y => by
      by_cases hy : y=e <;> simp [flag,hy])
  unfold dn mark flag
  by_cases hx : x j = e
  · rw [ite_eq_left hx]
    have h0 : Function.update x j e = x := by rw [← hx,Function.update_eq_self]
    rw [h0] at h
    have hv : av μ j F x = up μ e F j x + (1-occ μ e j)*F x := by linarith only [h]
    rw [hv]; ring
  · rw [ite_eq_right hx]; ring

omit [MeasurableSpace A] in
lemma mark_nn (e : A) (i : Fin m) (x : Vec m A) : 0 ≤ mark e i x := by
  unfold mark flag
  split <;> norm_num
end HC10.Adj
end
