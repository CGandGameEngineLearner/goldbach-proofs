module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ZMemRange
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.AddIdentity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory

section len
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ}

theorem relIdentity_5 {A B K : M.toSubmoduleSystem.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hB le_sup_right, M.rel_add (le_inf hA hB) (inf_le_left : A ⊓ B ≤ A), M.relIdentity, M.rel_inf]
  ring

theorem relBound_12 (A B S : M.toSubmoduleSystem.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  refine (M.relBound_2 _ (S ⊔ B) _).trans (add_le_add (M.relLeENNReal A S B) ?_)
  rw [M.relIdentity_7]

variable {A B S T : M.toSubmoduleSystem.Sub Unit} (W : SubReadSurjReadData M A B)

theorem relIdentity_15 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T :=
  W.relIdentity_15 Unit S T (by rwa [SubmoduleSystem.Sub.nIdentity]) (by rwa [SubmoduleSystem.Sub.nIdentity]) (by rwa [SubmoduleSystem.Sub.nIdentity])
    (by rwa [SubmoduleSystem.Sub.nIdentity])

theorem readIdentity (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T :=
  W.readIdentity Unit S T (by rwa [SubmoduleSystem.Sub.nIdentity]) (by rwa [SubmoduleSystem.Sub.nIdentity]) (by rwa [SubmoduleSystem.Sub.nIdentity])
    (by rwa [SubmoduleSystem.Sub.nIdentity])

theorem readEqRel (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have bot : W.read Unit B = ⊥ := by simpa only [SubmoduleSystem.Sub.nIdentity] using W.hReadEqBot Unit
  rw [FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.rank, ← bot, relIdentity_15 W hS hS' le_rfl (hS.trans hS')]

theorem subEqRel_2 (h : B ≤ A) : totalRank (W.N.Sub Unit) = (M.rel A B).toReal := by
  have top : W.read Unit A = ⊤ := by simpa only [SubmoduleSystem.Sub.nIdentity] using W.hReadEqTop Unit
  rw [totalRank, ← top, readEqRel W h le_rfl]

theorem sLeT_2 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← relIdentity_15 W hS hS' hT hT', W.N.rel_eq_zero_of_le h])

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : CardMonoCondition E E}

section order
variable (ρ : PreorderSubMonotoneTagData r)

theorem leSupRightLe (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.zMemRange e b a :=
  (ρ.isGLBEqMul _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem mulBoundInProof_195 (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.zMemRange e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa [mvPolynomialEqLam] using (ρ.isGLBEqMul ⟨0, 0⟩ (mvPolynomialEqLam 0 e) c b).1 ⟨y, hy, rfl⟩

theorem leRflLe (e : E) (b c : ℝ) : ρ.zMemRange e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using mulBoundInProof_195 ρ e b c le_rfl

theorem addBound_193 (e : E) (b c : ℝ) : ρ.zMemRange e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using mulBoundInProof_195 ρ e b (c + b) zero_le_one

theorem univLe (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.zMemRange e b ⟨0, c⟩ ≤ ρ.zMemRange e b' ⟨0, c'⟩ :=
  ρ.univInProof_2 _ _ hc hb

theorem powIdentity_32 (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) : ρ.zMemRange (y • e) (y * b) ⟨0, c⟩ = ρ.zMemRange e b ⟨0, c⟩ := by
  refine (ρ.isGLBEqMul _ _ _ _).unique ?_
  convert ρ.isGLBEqMul ⟨0, 0⟩ (mvPolynomialEqLam 0 e) c b using 1
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by simp only [mvPolynomialEqLam, smul_smul, mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    simp only [mvPolynomialEqLam, smul_smul, ← mul_assoc, div_mul_cancel₀ z hy.ne']

def computableGtTail (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem valueNonneg_100 (e : E) (b : ℝ) : 0 ≤ computableGtTail ρ e b := ENNReal.toReal_nonneg

abbrev AddMonoidAlgebraCondition : Type 1 := SubReadSurjReadData ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : TagMatrixIccData r) (ρ : PreorderSubMonotoneTagData r)
include h

theorem relEqENNReal_20 (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.relIdentity, ρ.relEqENNReal_3, h.ackMembershipEqExp, sub_zero, sub_zero]

theorem relEqOne : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by simp [relEqENNReal_20 h]

theorem leSupRightInProof : Nonempty (AddMonoidAlgebraCondition ρ) := primeLeIcc _ _ _ le_sup_right (by simp [relEqOne h])

theorem relDistinct_5 (e : E) (b c : ℝ) : ρ.M.rel (ρ.zMemRange e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [relEqENNReal_20 h]; exact ENNReal.ofReal_ne_top) (ρ.M.relBound_3 (leRflLe ρ e b c) _)

theorem eNNRealEqRel (e : E) (b : ℝ) : ENNReal.ofReal (computableGtTail ρ e b) = ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (relDistinct_5 h ρ e b 0)

theorem antitoneInProof_21 (e : E) : Antitone (computableGtTail ρ e) := fun _ _ hb =>
  ENNReal.toReal_mono (relDistinct_5 h ρ e _ 0) (ρ.M.relBound_3 (univLe ρ e le_rfl hb) _)

theorem oneBound_159 (e : E) (b : ℝ) : computableGtTail ρ e b ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← relEqOne h ρ]
  exact ρ.M.relBound_3 (leRflLe ρ _ _ _) _

theorem le_length_append_of_length_eq_zero (e : E) (b : ℝ) : computableGtTail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have := ρ.M.relBound_3 (addBound_193 ρ e b (-b)) (ρ.K ⟨0, 0⟩)
  rw [neg_add_cancel, relEqENNReal_20 h, add_comm, Real.exp_add] at this
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

private theorem addEqRel (e : E) (b b' : ℝ) : computableGtTail ρ e b + computableGtTail ρ (-e) b' =
    (ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩ ⊔ ρ.zMemRange (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.zMemRange e b ⟨0, 0⟩ ⊓ ρ.zMemRange (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  rw [relIdentity_5 (leSupRightLe ρ _ _ _) (leSupRightLe ρ _ _ _),
    ENNReal.toReal_add (relDistinct_5 h ρ _ _ _) (relDistinct_5 h ρ _ _ _), computableGtTail, computableGtTail]

theorem oneLeAdd (e : E) (b : ℝ) : 1 ≤ computableGtTail ρ e b + computableGtTail ρ (-e) (-b) := by
  rw [addEqRel h, h.leAntisymmSupLeEq_2, relEqOne h, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (relDistinct_5 h ρ _ _ _) (ρ.M.relBound_3 inf_le_left _))]
  simp

theorem addLeOne_2 (e : E) {b b' : ℝ} (hb : b' < b) : computableGtTail ρ e b + computableGtTail ρ (-e) (-b') ≤ 1 := by
  have indep : ρ.zMemRange e b ⟨0, 0⟩ ⊓ ρ.zMemRange (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.univBound_4 ρ e hb (fun _ : Unit => ⟨0, 0⟩) (fun _ : Unit => ⟨0, 0⟩)
  rw [addEqRel h, ρ.M.rel_eq_zero_of_le indep, add_zero]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← relEqOne h ρ]
  exact ρ.M.relBound_3 (sup_le (leRflLe ρ _ _ _) (leRflLe ρ _ _ _)) _

theorem subLeExp (e : E) (b : ℝ) : 1 - computableGtTail ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have h₁ := oneLeAdd h ρ e b
  have h₂ := le_length_append_of_length_eq_zero h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at h₂
  linarith

variable {ρ} (W : AddMonoidAlgebraCondition ρ)

theorem subEqOne_4 : totalRank (W.N.Sub Unit) = 1 := by rw [subEqRel_2 W le_sup_right, relEqOne h, ENNReal.toReal_one]

omit h in
theorem readIdentity_2 (e : E) (b : ℝ) : val (W.read Unit (ρ.zMemRange e b ⟨0, 0⟩)) = computableGtTail ρ e b :=
  readEqRel W (leSupRightLe ρ _ _ _) (leRflLe ρ _ _ _)

omit h in
private theorem antitoneGtRead (e : E) : Antitone fun b => W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (univLe ρ e le_rfl hb)

private theorem readEqIio (e : E) (b : ℝ) :
    W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.zMemRange e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb => antitoneGtRead W e (le_of_lt hb)) ?_
  obtain ⟨S, hS, hS', eq⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.zMemRange e b' ⟨0, 0⟩))
  rw [SubmoduleSystem.Sub.nIdentity] at hS hS'
  refine eq ▸ (W.read Unit).mono ((ρ.isGLBIdentity h.matrixInProof_95 _ _ _ _).2 ?_)
  rintro _ ⟨b', hb, rfl⟩
  exact sLeT_2 W hS hS' (leSupRightLe ρ e b' ⟨0, 0⟩) (leRflLe ρ _ _ _) (eq ▸ iInf₂_le b' hb)

private theorem readEqTop (e : E) : ⨆ b, W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) = ⊤ := by
  refine CompleteRankLattice.aEqTop_2 ?_
  have lim : Tendsto (fun b => 1 - Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_sub 1
  rw [subEqOne_4 h]
  refine le_of_tendsto' lim fun b => le_trans ?_ (RealValuedLattice.strictMonotoneLe_2 (le_iSup _ b))
  rw [readIdentity_2]
  linarith [subLeExp h ρ e b]

private theorem readEqBot (e : E) : ⨅ b, W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) = ⊥ := by
  refine CompleteRankLattice.aEqBot_2 ?_
  have lim : Tendsto (fun b => Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (‖e‖ ^ 2 / 2))
  refine ge_of_tendsto' lim fun b => le_trans (RealValuedLattice.strictMonotoneLe_2 (iInf_le _ b)) ?_
  rw [readIdentity_2]
  exact le_length_append_of_length_eq_zero h ρ e b

omit h in
private theorem integrableOnGtExp (C : ℝ) : IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  have := (Real.GammaIntegral_convergent (s := 2) two_pos).const_mul C
  refine IntegrableOn.congr_fun this (fun a _ => ?_) measurableSet_Ioi
  norm_num
  ring

private theorem integrableOnGtIoi_6 (e : E) : IntegrableOn (fun a => a * computableGtTail ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrableOnGtExp (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (antitoneInProof_21 h ρ e).measurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (valueNonneg_100 ρ e a))]
  exact mul_le_mul_of_nonneg_left (le_length_append_of_length_eq_zero h ρ e a) (le_of_lt ha)

private theorem integrableOnGtIio (e : E) : IntegrableOn (fun a => a * (1 - computableGtTail ρ e a)) (Iio 0) := by
  have int : IntegrableOn (fun a : ℝ => -a * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp a)) (Iio 0) := by
    simpa using (integrableOnGtExp (Real.exp (‖e‖ ^ 2 / 2))).comp_neg
  refine Integrable.mono' int
    (measurable_id.mul ((antitoneInProof_21 h ρ e).measurable.const_sub 1)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
  rw [norm_mul, Real.norm_of_nonpos (le_of_lt ha), Real.norm_of_nonneg (sub_nonneg.2 (oneBound_159 h ρ e a))]
  exact mul_le_mul_of_nonneg_left (subLeExp h ρ e a) (neg_nonneg.2 (le_of_lt ha))

theorem readGt_4 (e : E) : IsL2Filtration fun b => W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) where
  anti := antitoneGtRead W e
  left := readEqIio h W e
  top := readEqTop h W e
  bot := readEqBot h W e
  integrableOn_Ioi_mul_val := by simpa only [readIdentity_2] using integrableOnGtIoi_6 h e
  integrableOn_Iio_mul_sub_val := by simpa only [readIdentity_2, subEqOne_4 h] using integrableOnGtIio h e

def existsLogCard (e : E) : L2Filtration (W.N.Sub Unit) := L2Filtration.ofIsL2Filtration _ (readGt_4 h W e)

theorem stepEqRead (e : E) (b : ℝ) : (existsLogCard h W e).step b = W.read Unit (ρ.zMemRange e b ⟨0, 0⟩) := rfl

theorem realIdentity_3 (e : E) (b : ℝ) : (existsLogCard h W e).rankMeasure.real (Ici b) = computableGtTail ρ e b := by
  rw [L2Filtration.rankMeasure_Ici_eq_val_step, stepEqRead, readIdentity_2]

instance (e : E) : IsProbabilityMeasure (existsLogCard h W e).rankMeasure :=
  isProbabilityMeasure_iff_real.2 (by rw [L2Filtration.rankMeasure_univ, subEqOne_4 h])

instance (ξ η : E) : IsProbabilityMeasure (L2Filtration.jointRankMeasure (existsLogCard h W ξ) (existsLogCard h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [L2Filtration.measureIdentity_5, subEqOne_4 h])

end ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory
