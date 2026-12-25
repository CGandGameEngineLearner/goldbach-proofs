module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.PartitionStepFunctions.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace ArithmeticProofFramework.ClassDefReducibilityWarnTheory
open RadialMetricAction PartitionPath
set_option warn.classDefReducibility false

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I : Finset N} {x y w : PartitionPath N}

omit [DecidableEq N] in
theorem supEqLeftPosEq (h : x.IsFiltrationOn I) {t : ℝ} (ht : 0 < t) : x.restrict I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem valuationBoundIdentity_16 (hx : x.IsNonnegativeFiltration) {t : ℝ} (ht : t ≤ 0) : x.restrict I t = coordinatePartition I := by
  rw [PartitionPath.restrict, hx.2 t ht, bot_sup_eq]

theorem valuationBoundEqBot (I : Finset N) : coordinatePartition I ⊓ outsidePartition I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then ElimCondition.valuationBoundIff.1 e.1 n hn else ElimCondition.iffElimCondition.1 e.2 n hn

def aevalEqRange (φ : ℝ → SamplePartition N) : PartitionPath N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem iteEqRightNotGeEq (φ : ℝ → SamplePartition N) {t : ℝ} (ht : 0 < t) : aevalEqRange φ t = φ t := ite_eq_right ht.not_ge

theorem negIteEqLeft {φ : ℝ → SamplePartition N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).IsSupportedOn I) : (aevalEqRange φ).IsNonnegativeFiltration ∧ (aevalEqRange φ).IsFiltrationOn I := by
  have neg : ∀ t ≤ 0, aevalEqRange φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (aevalEqRange φ).IsFiltrationOn I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [iteEqRightNotGeEq φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [iteEqRightNotGeEq φ hs, iteEqRightNotGeEq φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (iteEqRightNotGeEq φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [iteEqRightNotGeEq φ ht, iteEqRightNotGeEq φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [iteEqRightNotGeEq φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [PartitionPath.restrict, neg t ht, bot_sup_eq, valuationBoundEqBot]

def aevalEqZero_3 (I : Finset N) (x : PartitionPath N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ partitionEntropy I (x t)}

theorem tBound_6 (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ aevalEqZero_3 I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, topEqZero_2] at h₂
  exact absurd hr h₂.not_gt

theorem bddAboveInProof (h : x.IsFiltrationOn I) {r : ℝ} (hr : 0 < r) : BddAbove (aevalEqZero_3 I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => tBound_6 h.mono hT hr ht⟩

theorem sSupNonneg (r : ℝ) : 0 ≤ sSup (aevalEqZero_3 I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem submoduleIdentity_20 (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {r : ℝ} (hr : 0 < r) : x.entropyQuantile I r = sSup (aevalEqZero_3 I x r) := by
  rw [PartitionPath.entropyQuantile]
  rcases le_or_gt r (partitionEntropy I (coordinatePartition I)) with hle | hgt
  · have hsetImpl : {t | r ≤ partitionEntropy I (x.restrict I t)} = Set.Iic 0 ∪ aevalEqZero_3 I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [valuationBoundIdentity_16 hx ht, hle, ht]
      · simp [supEqLeftPosEq h ht, aevalEqZero_3, ht]
    rw [hsetImpl]
    rcases (aevalEqZero_3 I x r).eq_empty_or_nonempty with he | hNeInProof
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (bddAboveInProof h hr) hNeInProof, csSup_Iic]
      exact max_eq_right (sSupNonneg r)
  · congr 1
    ext t
    have h₁ : partitionEntropy I (x.restrict I t) < r := (quotientSoundLe I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [supEqLeftPosEq h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem evalIffEqMul_4 (x : PartitionPath N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.dilate ξ).entropyQuantile I r = ξ * x.entropyQuantile I r := by
  rw [PartitionPath.entropyQuantile, PartitionPath.entropyQuantile, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem twoStepConditionEq (m : GaussianSeedModel N) (hw : w.IsNonnegativeFiltration) (hx : x.IsNonnegativeFiltration) (hy : y.IsNonnegativeFiltration) (wxImpl : OnCommonChain I w x)
    (wyImpl : OnCommonChain I w y) (idealQuotient : OnCommonChain I x y)
    (h : ∀ r, 0 < r → w.entropyQuantile I r = x.entropyQuantile I r + y.entropyQuantile I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := HasGaussianChainLaw.algebraMapMapRingHom m.mass leTopImpMap m.normal
  have key : ∀ {x y : PartitionPath N}, x.IsNonnegativeFiltration → y.IsNonnegativeFiltration → OnCommonChain I w x → OnCommonChain I x y →
      (∀ r, 0 < r → w.entropyQuantile I r = x.entropyQuantile I r + y.entropyQuantile I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy wxImpl idealQuotient h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have w2Impl := (wxImpl.evalIff one_pos two_pos).1
    rw [PartitionPath.evalIffEqX] at w2Impl
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (leTopImpMap.scale hx two_pos) w2Impl).2.1,
      (two I _ _ hx hy idealQuotient).2.1, entropyProfileDist, entropyProfileDist]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (valueNonneg_43 _ _)] at hr
    rw [evalIffEqMul_4 x two_pos, h r hr.1]
    push_cast
    ring
  refine RadialMetricAction.wIdentity_8 (key hx hy wxImpl idealQuotient h) ?_
  rw [key hy hx wyImpl idealQuotient.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem leOrGtInl (hw : Monotone w) (hx : x.IsNonnegativeFiltration) (hy : y.IsNonnegativeFiltration) (sSupInProof_6 : x.IsFiltrationOn I) (sSupInProof_5 : y.IsFiltrationOn I)
    (cardSubmodule : ∀ t, 0 < t → ∃ s, x t = w s) (expSymPowerSeries : ∀ t, 0 < t → ∃ s, y t = w s) : OnCommonChain I x y := by
  refine ⟨sSupInProof_6, sSupInProof_5, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [valuationBoundIdentity_16 hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [valuationBoundIdentity_16 hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := cardSubmodule s hs
  obtain ⟨t', ht'⟩ := expSymPowerSeries t ht
  rw [supEqLeftPosEq sSupInProof_6 hs, supEqLeftPosEq sSupInProof_5 ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def sumMemSubmodule_2 (a : ℝ) (x : PartitionPath N) : PartitionPath N := aevalEqRange fun t => x (t + a)

theorem monoFinite_2 (h : x.IsFiltrationOn I) {a : ℝ} (ha : 0 ≤ a) : (sumMemSubmodule_2 a x).IsNonnegativeFiltration ∧ (sumMemSubmodule_2 a x).IsFiltrationOn I := by
  refine negIteEqLeft (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem evalIffEqTop (Y : SamplePartition N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (PartitionPath.F Y).dilate a t = if t ≤ a then Y else ⊤ := by
  simp only [PartitionPath.dilate, PartitionPath.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem sSupIdentity_8 (h : x.IsFiltrationOn I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (aevalEqZero_3 I x r) = sSup (aevalEqZero_3 I ((PartitionPath.F (x a)).dilate a) r) + sSup (aevalEqZero_3 I (sumMemSubmodule_2 a x) r) := by
  have spanMemMatrixCondition : ∀ t, t ∈ aevalEqZero_3 I (sumMemSubmodule_2 a x) r ↔ 0 < t ∧ r ≤ partitionEntropy I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [sumMemSubmodule_2, iteEqRightNotGeEq _ ht]
  have hEvalIffIff : ∀ t, t ∈ aevalEqZero_3 I ((PartitionPath.F (x a)).dilate a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ partitionEntropy I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [evalIffEqTop _ ha ht]
    split_ifs with addBoundCls
    · simp [addBoundCls]
    · simp [addBoundCls, topEqZero_2, hr]
  rcases le_or_gt r (partitionEntropy I (x a)) with hle | hgt
  · have head : aevalEqZero_3 I ((PartitionPath.F (x a)).dilate a) r = Set.Ioc 0 a := by
      ext t; simp [hEvalIffIff, hle]
    have ha' : a ∈ aevalEqZero_3 I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with addBoundCls | addBoundCls
      · linarith [sSupNonneg (I := I) (x := sumMemSubmodule_2 a x) r]
      · have : t - a ∈ aevalEqZero_3 I (sumMemSubmodule_2 a x) r := (spanMemMatrixCondition _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (bddAboveInProof (monoFinite_2 h ha.le).2 hr) this]
    · have bdd := bddAboveInProof h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [spanMemMatrixCondition] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → partitionEntropy I (x t) < r := fun t ht => by
      rcases le_or_gt t a with addBoundCls | addBoundCls
      · rwa [first t ht addBoundCls]
      · exact (quotientSoundLe I (h.mono addBoundCls.le)).trans_lt hgt
    have e₁ : aevalEqZero_3 I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : aevalEqZero_3 I ((PartitionPath.F (x a)).dilate a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((hEvalIffIff t).1 ht).2
    have e₃ : aevalEqZero_3 I (sumMemSubmodule_2 a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((spanMemMatrixCondition t).1 ht).2
    simp [e₁, e₂, e₃]

theorem haPosEq (m : GaussianSeedModel N) (hx : x.IsNonnegativeFiltration) (h : x.IsFiltrationOn I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (PartitionPath.F (x a))) ⊞₂ m.F (sumMemSubmodule_2 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((PartitionPath.F (x a)).dilate a).IsNonnegativeFiltration := leTopImpMap.scale (iteEqLeftEvalIff hY) ha'
  have hEvalIffIdentity_4 := (zeroLeOneMove hY).evalIff ha'
  obtain ⟨tail, hTailMonoFinite⟩ := monoFinite_2 h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (PartitionPath.F (x a)).dilate a t = x s := fun t ht => by
    rw [evalIffEqTop _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, sumMemSubmodule_2 a x t = x s := fun t ht => ⟨t + a, iteEqRightNotGeEq _ ht⟩
  rw [← ((HasGaussianChainLaw.algebraMapMapRingHom m.mass leTopImpMap m.normal).2.1 _ (iteEqLeftEvalIff hY)).2.2.2 a ha.ne']
  refine twoStepConditionEq m hx head tail (leOrGtInl h.mono hx head h hEvalIffIdentity_4 v₀ v₁)
    (leOrGtInl h.mono hx tail h hTailMonoFinite v₀ v₂)
    (leOrGtInl h.mono head tail hEvalIffIdentity_4 hTailMonoFinite v₁ v₂) fun r hr => ?_
  rw [submoduleIdentity_20 hx h hr, submoduleIdentity_20 head hEvalIffIdentity_4 hr, submoduleIdentity_20 tail hTailMonoFinite hr, sSupIdentity_8 h ha' first hr]

end ArithmeticProofFramework.ClassDefReducibilityWarnTheory
