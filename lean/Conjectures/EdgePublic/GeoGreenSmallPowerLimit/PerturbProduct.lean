import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PerturbScalar

noncomputable section
namespace GLim.Perturbation
open MeasureTheory Set

def moment {X : Type} [MeasurableSpace X] (ρ : Measure X) (f : X → ℂ) (B : ℝ) : Prop :=
  (∀ᵐ x ∂ρ, 0 < ‖f x‖) ∧ Integrable (fun x => Real.log ‖f x‖ ^ 2) ρ ∧
    (∫ x, Real.log ‖f x‖ ^ 2 ∂ρ) ≤ B

lemma product_moment {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {ρ : Measure X} {σ : Measure W} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]
    {h : X × W → ℂ} (hm : Measurable h) {L : W → ℝ} (hi : Integrable L σ)
    (hb : ∀ w, moment ρ (fun x => h (x,w)) (L w)) :
    moment (ρ.prod σ) h (∫ w, L w ∂σ) := by
  have hm' : AEStronglyMeasurable (fun p => Real.log ‖h p‖ ^ 2) (ρ.prod σ) :=
    (hm.norm.log.pow_const 2).aestronglyMeasurable
  have hj : Integrable (fun p => Real.log ‖h p‖ ^ 2) (ρ.prod σ) := by
    refine (integrable_prod_iff' hm').mpr ⟨.of_forall fun w => (hb w).2.1,?_⟩
    refine hi.mono' (hm.norm.log.pow_const 2).stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable (.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hb w).2.2
  have hp : ∀ᵐ p ∂σ.prod ρ, 0 < ‖h p.swap‖ :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const
      (hm.comp measurable_swap).norm)).mpr (.of_forall fun w => (hb w).1)
  refine ⟨(Measure.measurePreserving_swap (μ := ρ) (ν := σ)).quasiMeasurePreserving.ae hp,
    hj,?_⟩
  rw [integral_prod_symm _ hj]
  exact integral_mono hj.integral_prod_right hi fun w => (hb w).2.2

variable {m : ℕ}

abbrev Samples (m : ℕ) := Fin m → ℝ
abbrev samples (m : ℕ) : Measure (Samples m) := Measure.pi (fun _ => segment)

def perturbSum (a : ℂ) (b : Fin m → ℂ) (w : Samples m) : ℂ :=
  a + ∑ i, coef (w i) * b i

lemma perturbSum_meas (a : ℂ) (b : Fin m → ℂ) : Measurable (perturbSum a b) :=
  measurable_const.add (Finset.measurable_fun_sum _ fun i _ =>
    (coef_meas.comp (measurable_pi_apply i)).mul measurable_const)

lemma perturbSum_dist (a : ℂ) (b : Fin m → ℂ) (w : Samples m) :
    |‖perturbSum a b w‖ - ‖a‖| ≤ ∑ i, ‖b i‖ := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [perturbSum, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (coef_norm _)

lemma perturbSum_budget {a : ℂ} {b : Fin m → ℂ} {M r : ℝ} (hr : 0 < r)
    (hu : ∀ w, ‖perturbSum a b w‖ ≤ M) (h : ∃ i, r ≤ ‖b i‖) :
    moment (samples m) (perturbSum a b) (budget M r) := by
  obtain ⟨i,hi⟩ := h
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e : ℝ × Samples m ≃ᵐ Samples (m+1) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
    have he : MeasurePreserving e (segment.prod (samples m)) (samples (m+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ => segment) i).symm
    let g := perturbSum a b
    have hb (w : Samples m) : moment segment (fun t => g (e (t,w))) (budget M r) := by
      have eq : (fun t => g (e (t,w))) =
          fun t => (a + ∑ j, coef (w j) * b (i.succAbove j)) + coef t * b i := by
        funext t
        rw [show g = perturbSum a b from rfl, perturbSum, Fin.sum_univ_succAbove _ i]
        simp only [e,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        ring
      rw [eq]
      apply scalar hr hi
      intro t
      exact le_trans (le_of_eq (congrArg norm (congrFun eq t).symm)) (hu _)
    obtain ⟨hp,hj,hl⟩ := product_moment (ρ := segment) (σ := samples m)
      ((perturbSum_meas a b).comp e.measurable)
      (integrable_const (budget M r)) hb
    have hpos := (MeasurePreserving.symm e he).quasiMeasurePreserving.ae hp
    refine ⟨?_,(he.integrable_comp_emb e.measurableEmbedding
      (g := fun w => Real.log ‖perturbSum a b w‖ ^ 2)).mp hj,?_⟩
    · simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hpos
    rw [← he.integral_comp']
    simpa only [integral_const,probReal_univ,one_smul,Function.comp_apply] using hl

end GLim.Perturbation
end
