module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.OfApply
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Measure

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : CardMonoCondition E E}
  (h : TagMatrixIccData r) {ρ : PreorderSubMonotoneTagData r} (W : AddMonoidAlgebraCondition ρ)
include h

theorem stepIdentity_75 (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (existsLogCard h W (y • e)).step b = (existsLogCard h W e).step (b / y) := by
  rw [stepEqRead, stepEqRead, ← powIdentity_32 ρ e hy, mul_div_cancel₀ b hy.ne']

theorem measureIdentity_32 (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    L2Filtration.jointRankMeasure (existsLogCard h W (s • ξ)) (existsLogCard h W (t • η)) =
      (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)).map fun p => (s * p.1, t * p.2) :=
  L2Filtration.measureIdentity _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), stepIdentity_75 h W ξ hs,
      stepIdentity_75 h W η ht, ← L2Filtration.jointRankMeasure_Ici_prod_Ici]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, div_le_iff₀' hs, div_le_iff₀' ht]

theorem mulIdentity_688 (e : E) {y : ℝ} (hy : 0 < y) : (existsLogCard h W (y • e)).rankMeasure = (existsLogCard h W e).rankMeasure.map (y * ·) :=
  L2Filtration.measureExtOfIciEq _ fun b => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, stepIdentity_75 h W e hy, ← L2Filtration.rankMeasure_Ici_eq_val_step]
    congr 1
    ext x
    simp [div_le_iff₀' hy]

theorem tailNegRealGt (e : E) : (existsLogCard h W (-e)).rankMeasure = (existsLogCard h W e).rankMeasure.map fun x => -x := by
  have tail_neg : ∀ c, ((existsLogCard h W e).rankMeasure.map fun x => -x).real (Ici c) = (existsLogCard h W e).rankMeasure.real (Iic (-c)) :=
    fun c => by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
      congr 1
      ext x
      simp
  have lower : ∀ b, (existsLogCard h W e).rankMeasure.real (Iio b) = 1 - computableGtTail ρ e b := fun b => by
    rw [L2Filtration.realEqStep_2, subEqOne_4 h, stepEqRead, readIdentity_2]
  refine measureExtOfIciEq_3 (fun c c' hc => ?_) fun c c' hc => ?_
  · have := addLeOne_2 h ρ e (neg_lt_neg hc)
    rw [neg_neg] at this
    rw [realIdentity_3, tail_neg]
    exact le_trans (by rw [lower]; linarith) (measureReal_mono Iio_subset_Iic_self)
  · have := oneLeAdd h ρ e (-c)
    rw [neg_neg] at this
    rw [realIdentity_3, tail_neg]
    exact (measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))).trans (by rw [lower]; linarith)

theorem eNNRealIdentity_13 (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(existsLogCard h W e).rankMeasure = ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ (e : E) {t : ℝ}, 0 < t → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(existsLogCard h W e).rankMeasure =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := eNNRealIdentity_5 h W (t • e)
    rwa [mulIdentity_688 h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul, Real.norm_of_nonneg ht.le]
      at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (neg_pos.2 ht)
    rw [tailNegRealGt, lintegral_map (by fun_prop) (by fun_prop)] at this
    simpa using this
  · simp
  · exact pos e ht

theorem integrableGtExp (e : E) (t : ℝ) : Integrable (fun x => Real.exp (t * x)) (existsLogCard h W e).rankMeasure :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    (by rw [eNNRealIdentity_13]; exact ENNReal.ofReal_ne_top)

theorem expIdentity_145 (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(existsLogCard h W e).rankMeasure = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
    eNNRealIdentity_13, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem gaussianRealIdentity_4 (e : E) : (existsLogCard h W e).rankMeasure = (gaussianReal 0 1).map (‖e‖ * ·) := by
  refine Measure.map_id.symm.trans (allIntegrableExpSetEq measurable_id (by fun_prop) (integrableGtExp h W e)
    (funext fun t => ?_))
  simp only [mgf, id, ← mul_assoc]
  rw [expIdentity_145, expIdentity_39]

theorem valueEqZero_766 (e : E) : (existsLogCard h W e).firstMoment = 0 := by
  rw [L2Filtration.firstMoment, gaussianRealIdentity_4, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal,
    mul_zero]

theorem stepEqRead_2 (ξ η : E) (a b : ℝ) : (existsLogCard h W ξ).step a ⊓ (existsLogCard h W η).step b =
    W.read Unit (ρ.zMemRange ξ a ⟨0, 0⟩ ⊓ ρ.zMemRange η b ⟨0, 0⟩) :=
  (readIdentity W (leSupRightLe ρ _ _ _) (leRflLe ρ _ _ _) (leSupRightLe ρ _ _ _) (leRflLe ρ _ _ _)).symm

theorem addEqMeasure (ξ η : E) :
    (existsLogCard h W (ξ + η)).rankMeasure = (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)).map fun p => p.1 + p.2 := by
  refine L2Filtration.addIdentity_180 (fun a b => ?_) (by simp [valueEqZero_766])
  rw [stepEqRead_2, stepEqRead]
  exact (W.read Unit).mono (h.addBound_163 ρ ξ η 0 a b)

theorem measureEqExp (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    expInProof_35 (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := expIdentity_145 h W (s • ξ + t • η) 1
  rw [addEqMeasure, measureIdentity_32 h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa only [one_mul, expInProof_35] using this

theorem measureInProof_16 (ξ η : E) : IntegrableExpCondition (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)) := by
  refine monoFunProp (fun s => ?_) fun t => ?_
  · have := integrableGtExp h W ξ s
    rw [← L2Filtration.map_fst_jointRankMeasure _ (existsLogCard h W η)] at this
    exact this.comp_measurable measurable_fst
  · have := integrableGtExp h W η t
    rw [← L2Filtration.map_snd_jointRankMeasure (existsLogCard h W ξ)] at this
    exact this.comp_measurable measurable_snd

theorem measureIdentity_22 (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η) = measureInProof_5 p q s := by
  refine measureExtOfCharFunDualEq (measureInProof_16 h W ξ η) (measureInProof_9 p q s) fun a ha b hb => ?_
  rw [measureEqExp h W ξ η ha hb, expIdentity_24, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, ← hp, ← hq, ← hs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  ring

end ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory
