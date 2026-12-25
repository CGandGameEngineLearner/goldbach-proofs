module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.GoodLam
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.DoubleFactorialLePow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

section Exact
variable {L : Type*} [CompleteRankLattice L]
private theorem iffTopLeIffAnti {z : L2Filtration L} {R : ℝ} : StepCondition z R ↔ z.LowStepFtopData R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
theorem StepCondition.mono {z : L2Filtration L} {R R' : ℝ} (h : StepCondition z R) (hR : R ≤ R') : StepCondition z R' :=
  iffTopLeIffAnti.2 ((iffTopLeIffAnti.1 h).mono hR)
theorem StepCondition.sizeLePow {z : L2Filtration L} {R : ℝ} (h : StepCondition z R) (hL : totalRank L = 1) : 0 ≤ R := not_lt.1 fun hR => by
  have e := congrArg val (h.1.symm.trans (h.2 (-R) (by linarith)))
  rw [CompleteRankLattice.val_bot, ← totalRank, hL] at e
  exact one_ne_zero e
theorem StepCondition.filterLeB {z : L2Filtration L} {R : ℝ} (h : StepCondition z R) (hL : totalRank L = 1) : radius z ≤ R ∧ |z.firstMoment| ≤ R :=
  have le := (iffTopLeIffAnti.1 h).filterLeB (h.sizeLePow hL) hL.le
  ⟨le, (L2Filtration.sqEqSqValueNonnegLe hL z).trans le⟩
theorem StepCondition.smul {z : L2Filtration L} {R : ℝ} (h : StepCondition z R) (c : ℝ≥0) : StepCondition (c • z) (c * R) :=
  iffTopLeIffAnti.2 ((iffTopLeIffAnti.1 h).smul c)
theorem StepCondition.natAbsInProof {z : L2Filtration L} {R : ℝ} (h : StepCondition z R) (c : ℝ) : StepCondition (z.shift c) (R + |c|) :=
  ⟨(iffTopLeIffAnti.1 h).low _ (by linarith [neg_abs_le c]), fun a ha => h.2 _ (by linarith [le_abs_self c])⟩
theorem StepCondition.box {y z : L2Filtration L} {R R' : ℝ} (h : StepCondition y R) (h' : StepCondition z R') :
    StepCondition (y ⊞₂ z) (R + R') := by
  refine ⟨top_le_iff.1 ?_, fun a ha => ?_⟩
  · have := L2Filtration.stepBoundInProof_3 y z (-R) (-R')
    rwa [h.1, h'.1, inf_idem, ← neg_add] at this
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [L2Filtration.stepEqIcc]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with hb | hb
    · exact inf_le_of_left_le (h.2 b hb).le
    · exact inf_le_of_right_le (h'.2 _ (by linarith)).le
theorem stepCondition_2 (a : ℝ≥0) (z : L2Filtration L) : StepCondition (z.truncate a) a := iffTopLeIffAnti.2 (z.lowIteEqLeft a)
theorem StepCondition.lamIdentity_2 {z : L2Filtration L} {a : ℝ≥0} (h : StepCondition z a) : z.truncate a = z := (iffTopLeIffAnti.1 h).lamIdentity_2
theorem distBound_2 (hL : totalRank L = 1) (y : L2Filtration L) {x : L2Filtration L} (hx : x.firstMoment = 0) :
    dist y.shiftByNegFirstMoment x ≤ dist y x ∧ |y.firstMoment| ≤ dist y x := by
  have e : x.shiftByNegFirstMoment = x := by rw [L2Filtration.shiftByNegFirstMoment, hx, neg_zero, L2Filtration.natAbsEqX]
  exact ⟨by simpa only [e] using L2Filtration.distBound_2 hL y x, by simpa only [hx, sub_zero] using L2Filtration.subLeDist_2 hL y x⟩

private theorem maxLePow_5 {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
theorem IntegrableDoubleFactorialCondition.distIdentity_15 {L : Type} [CompleteRankLattice L] {x : L2Filtration L} (h : IntegrableDoubleFactorialCondition x) {σ : ℝ} (hσ : radius x ≤ σ) {a : ℝ≥0} (ha : 0 < a)
    {k : ℕ} (hk : 1 ≤ k) : dist x (x.truncate a) ^ 2 ≤ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k := by
  have ha' : (0 : ℝ) < a := ha
  have fact : (Nat.doubleFactorial (2 * k - 1) : ℝ) ≤ (2 * k) ^ k := by exact_mod_cast doubleFactorialLePow k
  have := valueNonneg x
  calc dist x (x.truncate a) ^ 2 = ∫ t, max (|t| - a) 0 ^ 2 ∂x.rankMeasure := L2Filtration.distEqMax a x
    _ ≤ ∫ t, a ^ 2 / a ^ (2 * k) * t ^ (2 * k) ∂x.rankMeasure :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((h k).1.const_mul _)
          (.of_forall (maxLePow_5 ha' hk))
    _ ≤ a ^ 2 / a ^ (2 * k) * ((2 * k) ^ k * σ ^ (2 * k)) := by
        rw [integral_const_mul]
        gcongr
        exact (h k).2.trans (by gcongr)
    _ = _ := by rw [div_pow, mul_pow (2 * k : ℝ), ← pow_mul, ← pow_mul]; ring
private theorem powLeExp_6 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem distBound_23 (c : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ {L : Type} [CompleteRankLattice L] (x : L2Filtration L) (a : ℝ≥0), IntegrableDoubleFactorialCondition x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * radius x ≤ a → dist x (x.truncate a) ≤ s.tiImpl c := by
  filter_upwards [lamBound_2, lamBound 1 (4 * c), antitoneStrictBound] with s ⟨ht, hl, hJImpl⟩ hJcImpl ⟨_, _, tiImpl, _⟩ L _ x a hx ha hσ
  have hAlgebraMapNeZero : 0 < s.lam := by linarith
  have hJ0Impl : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := iffDistEqZeroDistIdentity.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (valueNonneg x))
    have range : StepCondition x (0 : ℝ≥0) := zero ▸ ⟨L2Filtration.constEqTop_2 (by simp), fun _ => L2Filtration.constEqBot_3⟩
    rw [range.lamIdentity_2, dist_self]
    exact (tiImpl c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (tiImpl c).le two_ne_zero).1 ?_
  calc dist x (x.truncate a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * radius x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.distIdentity_15 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact powLeExp_6 ht pos (valueNonneg x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log hJ0Impl]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hJcImpl
    _ = s.tiImpl c ^ 2 := by rw [Sc.tiImpl, inv_pow]; field
end Exact

section Model
variable {K : Type} [Field K] {W : GaussianGeometry K}
theorem lawGaussianReal {x : PartitionPath MixedAlphabetIndex} (h : x.IsFinitelySupportedFiltration) : IntegrableDoubleFactorialCondition (W.F x) := fun k => by
  have law : (W.F x).rankMeasure = (ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z := by
    refine L2Filtration.measureExtOfIciEq _ fun a => ?_
    rw [FiniteMassSubmoduleSystem.subCardEq, W.stepEqNorm h, gaussianRealReal, map_measureReal_apply (by fun_prop) measurableSet_Ici]
    rfl
  rw [law, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
    (W.normIdentity h).2]
  simp only [Function.comp_def, mul_pow, integral_const_mul, gaussianRealEqDoubleFactorial]
  exact ⟨(integrableGtGaussianReal_2 _).const_mul _, (mul_comm _ _).le⟩
theorem submoduleCondition (I : Finset MixedAlphabetIndex) : (PartitionPath.negativeStep ⊤ I).IsFinitelySupportedFiltration := ⟨I, PartitionPath.submoduleCondition_2 le_top⟩
end Model
theorem submoduleSizeSubmoduleCondition {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) : IntegrableDoubleFactorialCondition (entropyFiltration W Z) :=
  lawGaussianReal (setoidKer h)
theorem powEqSubmoduleSize {K : Type} [Field K] {W : GaussianGeometry K} (I : Finset MixedAlphabetIndex) :
    IntegrableDoubleFactorialCondition (negCoordinateFiltration W I) ∧ radius (negCoordinateFiltration W I) ^ 2 = H (submoduleSize I) :=
  ⟨lawGaussianReal (submoduleCondition I), by rw [(matrixIdentity_21 (submoduleSize_3 (W := W) I)).1, radius_sq_entropyFiltration_eq_entropy (submoduleSize_4 I).1]⟩
theorem actStepConditionEq {K : Type} [Field K] {W : GaussianGeometry K} (g : mixedRenamingGroup) (a : ℝ≥0) (u : W.M.F) :
    g • u.truncate a = (g • u).truncate a := L2Filtration.stepIdentityApplyIteEq_2 _ (W.rank_act g Unit) (W.act.hom g).appEqTop a u
theorem StepCondition.projSubmoduleMatrix {K : Type} [Field K] {W : GaussianGeometry K} {Γ : Type} (Z : MixedSampleSpace → Γ) {u : W.M.F} {R : ℝ}
    (h : StepCondition u R) : StepCondition (projFixedByStabilizer Z u) R := by
  lift R to ℝ≥0 using h.sizeLePow W.mass
  have cc := (submoduleMatrixIsClosed (X := W.M.F) Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2
  have fix : IsFixedByStabilizer Z ((ResidueGeometry.projFixedByStabilizer Z u).truncate R) := fun g hg =>
    (actStepConditionEq g R _).trans (congrArg _ (IsCompleteCAT0.projMembership cc u g hg))
  have isOpenMemTarget := (L2Filtration.lipschitzWithGtLam R).dist_le_mul u (ResidueGeometry.projFixedByStabilizer Z u)
  rw [h.lamIdentity_2, NNReal.coe_one, one_mul] at isOpenMemTarget
  rw [ResidueGeometry.projFixedByStabilizer, ← IsCompleteCAT0.pEqProj cc fix isOpenMemTarget]
  exact stepCondition_2 R _
theorem stepCondition_6 {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    {u : L2Filtration L} {δ R : ℝ} : (StepCondition u R → StepCondition (L2Filtration.mapRankPreserving f hvImpl ht u) R) ∧
      (StepStepConditionCondition u δ R → StepStepConditionCondition (L2Filtration.mapRankPreserving f hvImpl ht u) δ R) :=
  have range : StepCondition u R → StepCondition (L2Filtration.mapRankPreserving f hvImpl ht u) R := fun h =>
    ⟨(congrArg f h.1).trans ht, fun a ha => (congrArg f (h.2 a ha)).trans (L2Filtration.botIdentity_2 f hvImpl)⟩
  ⟨range, fun h => ⟨fun a => congrArg f (h.1 a), range h.2⟩⟩
theorem stepCondition_3 {K : Type} [Field K] {W : GaussianGeometry K} (g : mixedRenamingGroup) {u : W.M.F} {δ R : ℝ} :
    (StepCondition u R → StepCondition (g • u) R) ∧ (StepStepConditionCondition u δ R → StepStepConditionCondition (g • u) δ R) :=
  stepCondition_6 _ (W.rank_act g Unit) (W.act.hom g).appEqTop

end ArithmeticProofFramework.ResidueGeometry
