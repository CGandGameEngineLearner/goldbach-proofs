module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.Length
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.L2Filtration
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L] {T K : L} {x : L2Filtration L} {c : ℝ}

theorem matrixLeMul_2 (h : K ≤ T) (hc : T ⊓ x.step c ≤ K) :
    conePairing (ofLatticeElement T) x - conePairing (ofLatticeElement K) x ≤ c * (val T - val K) := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : finrankBound K T x ≤ const c := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [constEqTop_2 ha]; exact le_top
    · rw [constEqBot_3 ha]
      change x.step a ⊓ T ⊔ K ≤ K
      exact sup_le ((le_inf inf_le_right (inf_le_left.trans (x.anti ha.le))).trans hc) le_rfl
  have mean := cardBound_15 le
  rwa [finrankBoundEqMatrix, cardEqC] at mean

theorem mulLeMatrix_2 (h : K ≤ T) (hc : T ≤ x.step c) : c * (val T - val K) ≤ conePairing (ofLatticeElement T) x - conePairing (ofLatticeElement K) x := by
  have : Fact (K ≤ T) := ⟨h⟩
  have le : const c ≤ finrankBound K T x := fun a => by
    rcases le_or_gt a c with ha | ha
    · rw [constEqTop_2 ha]
      change T ≤ x.step a ⊓ T ⊔ K
      exact le_sup_of_le_left (le_inf (hc.trans (x.anti ha)) le_rfl)
    · rw [constEqBot_3 ha]; exact bot_le
  have mean := cardBound_15 le
  rwa [finrankBoundEqMatrix, cardEqC] at mean

private theorem stepBoundInProof_41 (T K : L) {a b : ℝ} (h : b ≤ a) :
    (ofLatticeElement T).step a ⊓ (ofLatticeElement K).step b ≤ (ofLatticeElement (T ⊔ K)).step a ⊓ (ofLatticeElement (T ⊓ K)).step b := by
  refine le_inf (inf_le_left.trans ?_) ((inf_le_inf_right _ ((ofLatticeElement T).anti h)).trans ?_)
  · simp only [stepEqBot_2]
    split_ifs <;> simp
  · simp only [stepEqBot_2]
    split_ifs <;> simp

theorem iInfMonoEq (T K : L) : ofLatticeElement T ⊞₂ ofLatticeElement K = ofLatticeElement (T ⊔ K) ⊞₂ ofLatticeElement (T ⊓ K) := by
  refine xEqY_7 (fun c => ?_) ?_
  · rw [stepEqIcc, stepEqIcc]
    refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
    rcases le_total (c' - a) a with h | h
    · exact le_iSup_of_le a (stepBoundInProof_41 T K h)
    · refine le_iSup_of_le (c' - a) ?_
      rw [inf_comm, sup_comm T, inf_comm T, sub_sub_cancel]
      exact stepBoundInProof_41 K T h
  · simp only [addIdentity, matrixIdentityEq, RealValuedLattice.val_sup_add_val_inf, le_refl]

theorem stepBoundInProof_6 (x y : L2Filtration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) :=
  stepBoundInProof_3 x y a b

end ArithmeticProofFramework.L2Filtration

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction RealValuedLattice

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.subalgebraInProof_3}

theorem oneIdentity_61 : ArithmeticProofFramework.totalRank S.SubGtCarrier = 1 :=
  tendsto_nhds_unique S.hyperfilterNeMul.tendstoGtLam_4 (by simpa only [TransIsBigOCeilLtAddOneTheory.matrixIdentity_7] using tendsto_const_nhds)

private theorem distIdentity_160 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    dist (S.hySumMem y i) (S.hySumMem y' i) = dist (y i) (y' i) / S.lam i := by
  rw [hySumMem, hySumMem, RadialMetricAction.distIdentity, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem matrixIdentity_551 (y y' : ℕ → S.A.M.F) (i : ℕ) :
    RadialMetricAction.conePairing (S.hySumMem y i) (S.hySumMem y' i) = RadialMetricAction.conePairing (y i) (y' i) / (S.lam i : ℝ) ^ 2 := by
  rw [hySumMem, hySumMem, matrixIdentity_4, matrixIdentity_2, NNReal.coe_inv, NNReal.coe_natCast]
  ring

private theorem lamIdentity_87 (y : ℕ → S.A.M.F) (i : ℕ) : (S.hySumMem y i).firstMoment = (y i).firstMoment / S.lam i := by
  rw [hySumMem, L2Filtration.mulIdentity_2, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]

private theorem stepIdentity_64 (y : ℕ → S.A.M.F) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) (a : ℝ) :
    (S.hySumMem y i).step a = (y i).step (a * S.lam i) := by
  have ne : (S.lam i : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith))
  rw [hySumMem, L2Filtration.stepBoundInProof ne, NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]

private theorem lowIntFilterUpwards {a : ℝ≥0} (h : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) ⌈(a : ℝ) * S.lam i⌉₊) :
    L2Filtration.FilterDistCondition R.U (S.hySumMem y) := by
  refine .lowInt (a + 1) ?_
  filter_upwards [h, S.lamBound_3] with i hi h₁
  refine ((hi.existsComputableEffectiveCase.smul _).mono ?_).lamIdentity_2
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  push_cast
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

private theorem InlCondition.lamGt (h : S.InlCondition y x.1) : L2Filtration.FilterDistCondition R.U (S.hySumMem y) := by
  refine .rootFilter fun ε hε => ?_
  obtain ⟨w, hw, close⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', rep, lab⟩ := Set.mem_iUnion.1 hw
  refine ⟨S.hySumMem y', lowIntFilterUpwards lab, ?_⟩
  simp only [distIdentity_160]
  exact (h.tendstoGtDist rep).eventually_le_const close

theorem InlCondition.supIdentityIdentity_11 (h : S.InlCondition y x.1) : L2Filtration.FilterDistCondition R.U (S.hySumMem y) ∧ S.hyperfilterNeMul.mvPolynomialIffHyperfilter (S.hySumMem y) = S.supIdentity x := by
  refine ⟨h.lamGt, dist_eq_zero.1 ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtDist h.lamGt (InlCondition.lamGt (S.inlConditionRep x))
  simp only [distIdentity_160] at lim
  exact (tendsto_nhds_unique lim (h.tendstoGtDist (S.inlConditionRep x))).trans (dist_self _)

theorem supIdentity_8 : MetricSpaceMatrixSlData S.supIdentity := by
  refine ⟨fun x z => ?_⟩
  have lim := S.hyperfilterNeMul.tendstoGtLim (InlCondition.lamGt (S.inlConditionRep x)) (InlCondition.lamGt (S.inlConditionRep z))
  simp only [matrixIdentity_551] at lim
  exact tendsto_nhds_unique lim (InlCondition.tendstoGtLim (S.inlConditionRep x) (S.inlConditionRep z))

theorem supIdentityEqZero (x : S.X) : (S.supIdentity x).firstMoment = 0 := by
  have lim := S.hyperfilterNeMul.tendstoGtLim_2 (InlCondition.lamGt (S.inlConditionRep x))
  simp only [lamIdentity_87] at lim
  exact tendsto_nhds_unique lim (S.inlConditionRep x).1.mean.tendsto_div_nhds_zero

theorem injectiveSupIdentity : Function.Injective S.supIdentity := fun x z h =>
  dist_eq_zero.1 (by rw [← supIdentity_8.distIdentity_32, h, dist_self])

private theorem monotoneIdealInclusion (h : ∀ᶠ i in (R.U : Filter ℕ), T i ≤ T' i) : S.idealInclusion T ≤ S.idealInclusion T' :=
  S.hyperfilterNeMul.clsIffTendsto.2 (tendsto_const_nhds.congr' (h.mono fun _ hi => (relEqZero hi).symm))

theorem InlCondition.idealInclusionLeCls (h : S.InlCondition y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (le : β ≤ β') :
    S.idealInclusion (fun i => (y i).step (b i)) ≤ (S.supIdentity x).step β := by
  rw [← h.supIdentityIdentity_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine le_iInf₂ fun c hc => monotoneIdealInclusion ?_
  filter_upwards [hb.eventually_const_le (lt_of_lt_of_le hc le), S.lamBound_3] with i hi h₁
  rw [stepIdentity_64 y h₁]
  exact (y i).anti ((le_div_iff₀ (by linarith)).1 hi)

theorem InlCondition.supIdentityLeIdealInclusion (h : S.InlCondition y x.1) {b : ℕ → ℝ} {β β' : ℝ}
    (hb : Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β')) (lt : β' < β) :
    (S.supIdentity x).step β ≤ S.idealInclusion fun i => (y i).step (b i) := by
  obtain ⟨c, hc, hc'⟩ := exists_between lt
  rw [← h.supIdentityIdentity_11.2, S.hyperfilterNeMul.stepEqIio h.lamGt]
  refine (iInf₂_le c hc').trans (monotoneIdealInclusion ?_)
  filter_upwards [hb.eventually_le_const hc, S.lamBound_3] with i hi h₁
  rw [stepIdentity_64 y h₁]
  exact (y i).anti ((div_le_iff₀ (by linarith)).1 hi)

private theorem cLeLam_2 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ S.lam i * R.J i :=
  (S.tendstoGtLam_3.atTop_mul_atTop₀ UltrafilterFilterAtTopUniformOnData.tendstoFilter).eventually_ge_atTop c

private theorem matrixInProof_24.filterLeDeg (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ),
    -(C * (S.lam i * R.J i)) ≤ S.d.deg (T i ⊔ T' i) + S.d.deg (T i ⊓ T' i) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine ⟨C + C' + 1, ?_⟩
  filter_upwards [hC, hC', cLeLam_2 (S := S) 4] with i hi hi' four
  have main := S.d.degBoundInProof (h.word i) (h'.word i)
  have polynomialMvPolynomial_2 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ (T i) (T' i) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Fintype.card_unit, Nat.cast_one] at main
  linarith

theorem matrixInProof_24.submoduleEqTop (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : S.matrixInProof_24 (T ⊔ T') :=
  ⟨fun i => ArithmeticGaussianGeometry.submoduleSystemSup (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_right (S.d.nonpos _ (ArithmeticGaussianGeometry.submoduleSystemInf (h.word i) (h'.word i))))⟩

theorem matrixInProof_24.degreeOfLeN (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : S.matrixInProof_24 (T ⊓ T') :=
  ⟨fun i => ArithmeticGaussianGeometry.submoduleSystemInf (h.word i) (h'.word i), (h.filterLeDeg h').imp fun _ hC => hC.mono fun i hi =>
    hi.trans (add_le_of_nonpos_left (S.d.nonpos _ (ArithmeticGaussianGeometry.submoduleSystemSup (h.word i) (h'.word i))))⟩

private theorem matrixInProof_24.filterLeLam (h : S.matrixInProof_24 T) :
    ∃ C : ℝ, ∀ᶠ i in (R.U : Filter ℕ), |S.d.deg (T i)| ≤ C * (S.lam i * R.J i) :=
  h.deg.imp fun _ hC => hC.mono fun i hi => by
    rw [abs_of_nonpos (S.d.nonpos _ (h.word i))]
    linarith

theorem matrixInProof_24.tendstoGtDeg (h : S.matrixInProof_24 T) :
    Tendsto (fun i => S.d.deg (T i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ringHomEqSupport T)) := by
  obtain ⟨C, hC⟩ := h.filterLeLam
  refine tendstoTendstoGt R.U (C := C) ?_
  filter_upwards [hC, cLeLam_2 (S := S) 1] with i hi h₁
  rwa [abs_div, abs_of_pos (one_pos.trans_le h₁), div_le_iff₀ (one_pos.trans_le h₁)]

private theorem ceilNonposCastOne (U : S.A.M.Sub Unit) : BinaryForms.IsIntegerStepWithin (L2Filtration.ofLatticeElement U) 1 := by
  refine ⟨fun a => ?_, L2Filtration.stepEqTop U (by simp), L2Filtration.stepEqBot_3 U (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by exact_mod_cast Int.ceil_le (z := 0)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by exact_mod_cast Int.ceil_le (z := 1)
  simp only [L2Filtration.stepEqBot_2, low, high]

private theorem lamMemIcc (T : S.subalgebraInProof_3) (i : ℕ) :
    ((⌊(S.lam i : ℝ) * FiniteMassSubmoduleSystem.rank (T i)⌋ : ℤ) : ℝ) ∈ Set.Icc (0 : ℝ) (S.lam i) := by
  have h₀ : 0 ≤ FiniteMassSubmoduleSystem.rank (T i) := CompleteRankLattice.padicValRatNonneg (T i)
  have h₁ : FiniteMassSubmoduleSystem.rank (T i) ≤ 1 := (CompleteRankLattice.leTopOrdNonnegLe (T i)).trans_eq (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A)
  exact ⟨by exact_mod_cast Int.floor_nonneg.2 (by positivity),
    (Int.floor_le _).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₁)⟩

theorem supportMonomialLam (T : S.subalgebraInProof_3) (i : ℕ) : BinaryForms.IsIntegerStepWithin (S.lamNatAbs T i) (S.lam i) := by
  have lab := (ceilNonposCastOne (T i)).smul (S.lam i)
  have shift := lamMemIcc T i
  refine ⟨?_, ?_, lab.existsComputableEffectiveCase.high _ ?_⟩
  · simpa only [lamNatAbs, Int.cast_neg] using (lab.natAbsInProof (-⌊(S.lam i : ℝ) * FiniteMassSubmoduleSystem.rank (T i)⌋)).1
  · rw [lamNatAbs, L2Filtration.natAbsEqStep, L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.zModEqCone]
    split_ifs
    · exact L2Filtration.constEqTop_2 (by linarith [shift.2])
    · exact L2Filtration.stepEqTop _ (div_nonpos_of_nonpos_of_nonneg (by linarith [shift.2]) (NNReal.coe_nonneg _))
  · push_cast
    linarith [shift.1]

private theorem fractIdentity_2 (T : S.subalgebraInProof_3) (i : ℕ) : (S.lamNatAbs T i).firstMoment = Int.fract (S.lam i * FiniteMassSubmoduleSystem.rank (T i)) := by
  rw [lamNatAbs, L2Filtration.natAbsEqAdd, L2Filtration.mulIdentity_2, L2Filtration.matrixIdentityEq, TransIsBigOCeilLtAddOneTheory.matrixIdentity_7, Int.fract, FiniteMassSubmoduleSystem.subCardEq,
    NNReal.coe_natCast]
  ring

private theorem lamIdentity_47 (T : S.subalgebraInProof_3) (i : ℕ) : S.d.D (S.lamNatAbs T i) = -(S.lam i * S.d.deg (T i)) := by
  rw [lamNatAbs, S.d.natAbsEqMul_2, S.d.degIdentity, NNReal.coe_natCast, mul_neg]

private theorem matrixInProof_24.wordSmul (h : S.matrixInProof_24 T) : S.IntegralIdentityLogCondition (S.lamNatAbs T) := by
  refine ⟨fun i => ((ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop (h.word i)).smul _).natAbsInProof _, ⟨S.lam, supportMonomialLam T, TransIsBigOCeilLtAddOneTheory.lamEqFilter S⟩,
    TransIsBigOCeilLtAddOneTheory.fEqFilter S (TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (c := 1) (.of_forall fun i => ?_)), ?_⟩
  · rw [fractIdentity_2, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  · obtain ⟨C, hC⟩ := h.filterLeLam
    refine .of_bound C ?_
    filter_upwards [hC, TransIsBigOCeilLtAddOneTheory.lamPos S] with i hi pos
    rw [lamIdentity_47, Real.norm_of_nonneg pos.le, norm_neg, norm_mul, Real.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans_eq (by ring)

theorem matrixInProof_24.inlCondition_3 (h : S.matrixInProof_24 T) : S.InlCondition (S.lamNatAbs T) (S.isAlgClosedIsLocalRing T).1 := by
  obtain ⟨w, hw⟩ := h.wordSmul.idealBound_2 ⟨1, .of_forall fun i => by
    simpa only [one_mul] using (supportMonomialLam T i).existsComputableEffectiveCase.filterLeB (Nat.cast_nonneg _) (TransIsBigOCeilLtAddOneTheory.matrixIdentity_7 S.A).le⟩
  have bdd : w ∈ S.lamInProof_5 1 := ⟨_, hw, .of_forall fun i => by simpa using supportMonomialLam T i⟩
  have ex : ∃ x : S.X, S.InlCondition (S.lamNatAbs T) x.1 := ⟨⟨w, lamInProof_5.powDvdIdeal bdd⟩, hw⟩
  rw [isAlgClosedIsLocalRing, dite_eq_left ex]
  exact ex.choose_spec

theorem matrixInProof_24.negCongrEq (h : S.matrixInProof_24 T) : S.ht (S.lamNatAbs T) = -S.ringHomEqSupport T := by
  refine subEqZeroAbsNonposIffGt (h.tendstoGtDeg.neg.congr' ?_)
  filter_upwards [S.lamBound_3] with i h₁
  rw [lamIdentity_47, sq, mul_assoc, neg_div, mul_div_mul_left _ _ (by linarith)]

theorem matrixInProof_24.inlConditionTransEqLe (h : S.matrixInProof_24 T) : S.D (S.isAlgClosedIsLocalRing T) ≤ -S.ringHomEqSupport T := (S.csInfLeInlConditionLe h.inlCondition_3).trans_eq h.negCongrEq

private theorem natAbsIdentity_27 (T : S.subalgebraInProof_3) {i : ℕ} (hi : (1 : ℝ) ≤ S.lam i) : S.hySumMem (S.lamNatAbs T) i =
    (L2Filtration.ofLatticeElement (T i)).shift (-(((⌊(S.lam i : ℝ) * FiniteMassSubmoduleSystem.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)) := by
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepIdentity_64 _ hi, lamNatAbs, L2Filtration.natAbsEqStep, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof ne, NNReal.coe_natCast]
  congr 1
  field_simp

private theorem tendstoGtLam_29 (T : S.subalgebraInProof_3) : Tendsto (fun i => ((⌊(S.lam i : ℝ) * FiniteMassSubmoduleSystem.rank (T i)⌋ : ℤ) : ℝ) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (val (S.idealInclusion T))) := by
  have small := TransIsBigOCeilLtAddOneTheory.tendstoGtLam_5 S (f := fun i => Int.fract (S.lam i * FiniteMassSubmoduleSystem.rank (T i))) (c := 1)
    (.of_forall fun i => (abs_of_nonneg (Int.fract_nonneg _)).trans_le (Int.fract_lt_one _).le)
  have lim := (S.hyperfilterNeMul.tendstoGtAtTop_8 T).sub small
  rw [sub_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.lamBound_3] with i h₁
  rw [Int.fract, FiniteMassSubmoduleSystem.subCardEq]
  field_simp
  ring

theorem matrixInProof_24.supIdentityEqIdealInclusion (h : S.matrixInProof_24 T) : S.supIdentity (S.isAlgClosedIsLocalRing T) = (L2Filtration.ofLatticeElement (S.idealInclusion T)).shiftByNegFirstMoment := by
  rw [← h.inlCondition_3.supIdentityIdentity_11.2, S.hyperfilterNeMul.limsupCongrMonoEq (S.lamBound_3.mono fun _ => natAbsIdentity_27 T),
    (S.hyperfilterNeMul.natAbsIdentity_18 (S.hyperfilterNeMul.clsIdentity_3 T).1 (tendstoGtLam_29 T).neg).2, (S.hyperfilterNeMul.clsIdentity_3 T).2, L2Filtration.shiftByNegFirstMoment,
    L2Filtration.matrixIdentityEq]

theorem matrixInProof_24.matrixIdentity_370 (h : S.matrixInProof_24 T) (x : S.X) : MetricSpaceZeroMulActionCombClass.matrixInProof (S.isAlgClosedIsLocalRing T) x = RadialMetricAction.conePairing (L2Filtration.ofLatticeElement (S.idealInclusion T)) (S.supIdentity x) := by
  rw [← supIdentity_8.matrixInProof, h.supIdentityEqIdealInclusion, L2Filtration.shiftByNegFirstMoment, L2Filtration.matrixIdentity_33, supIdentityEqZero, mul_zero, add_zero]

theorem matrixInProof_24.distLeIdealInclusion (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') : dist (S.isAlgClosedIsLocalRing T) (S.isAlgClosedIsLocalRing T') ^ 2 ≤ rankDistance (S.idealInclusion T) (S.idealInclusion T') := by
  rw [← supIdentity_8.distIdentity_32, h.supIdentityEqIdealInclusion, h'.supIdentityEqIdealInclusion, ← L2Filtration.distIdentity_19]
  exact pow_le_pow_left₀ dist_nonneg (L2Filtration.distBound_2 oneIdentity_61 _ _) 2

private theorem addIdentityNegAddRevEq {L : Type*} [CompleteRankLattice L] (u v : L2Filtration L) : u.shiftByNegFirstMoment ⊞₂ v.shiftByNegFirstMoment = (u ⊞₂ v).shiftByNegFirstMoment := by
  rw [L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.shiftByNegFirstMoment, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq, L2Filtration.natAbsIdentity_2, RadialMetricAction.boxMidIdentityEq,
    L2Filtration.natAbsIdentity, L2Filtration.addIdentity, neg_add_rev]

theorem matrixInProof_24.supIdentityBoxEq (h : S.matrixInProof_24 T) (h' : S.matrixInProof_24 T') :
    (S.isAlgClosedIsLocalRing T ⊞ S.isAlgClosedIsLocalRing T' : S.X) = S.isAlgClosedIsLocalRing (T ⊔ T') ⊞ S.isAlgClosedIsLocalRing (T ⊓ T') := by
  refine injectiveSupIdentity ?_
  rw [supIdentity_8.box, supIdentity_8.box, h.supIdentityEqIdealInclusion, h'.supIdentityEqIdealInclusion, (h.submoduleEqTop h').supIdentityEqIdealInclusion, (h.degreeOfLeN h').supIdentityEqIdealInclusion, addIdentityNegAddRevEq, addIdentityNegAddRevEq,
    S.idealInclusionIdentity, S.idealInclusionIdentity_2, L2Filtration.iInfMonoEq]

end IndepCondition
end ArithmeticProofFramework.Ultralimits
