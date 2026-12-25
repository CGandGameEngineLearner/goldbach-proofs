module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction L2Filtration

namespace StepCondition
variable {L : Type*} [CompleteRankLattice L] {x y : L2Filtration L} {R R' : ℝ}

theorem stepEqTop_2 (h : StepCondition x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := top_le_iff.1 (h.1 ▸ x.anti ha)

theorem negLeNegTransLt (h : StepCondition x R) (hR : R ≤ R') : StepCondition x R' :=
  ⟨h.stepEqTop_2 (neg_le_neg hR), fun a ha => h.2 a (hR.trans_lt ha)⟩

theorem valueNonneg_3 (h : StepCondition x R) (hm : totalRank L = 1) : 0 ≤ R := by
  by_contra! hR
  have h₁ : (⊤ : L) = ⊥ := h.1.symm.trans (h.2 (-R) (by linarith))
  rw [totalRank, h₁, CompleteRankLattice.val_bot] at hm
  exact zero_ne_one hm

theorem inlConditionLeDist (A : ℝ≥0) (x : L2Filtration L) : StepCondition (x.truncate A) A :=
  ⟨by simp [stepIdentity], fun a ha => by
    have : ¬ a ≤ -(A : ℝ) := by linarith [A.coe_nonneg]
    simp [stepIdentity, this, ha.not_ge]⟩

theorem eqTopIffLeIInf (hx : StepCondition x R) (hy : StepCondition y R) : StepCondition (x ⊞₂ y) (2 * R) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [stepEqIcc, eq_top_iff]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-R) ?_
    rw [hx.1, hy.stepEqTop_2 (by linarith [mem_Iio.1 hc']), inf_idem]
  · obtain ⟨c', h₁, h₂⟩ := exists_between hc
    rw [stepEqIcc, eq_bot_iff]
    refine iInf₂_le_of_le c' h₂ (iSup_le fun a => ?_)
    rcases lt_or_ge R a with h | h
    · rw [hx.2 a h, bot_inf_eq]
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]

private theorem aLeAdd_3 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  rw [zero_add, sub_zero, mul_comm, ← div_le_iff₀ hδ]
  exact Int.le_ceil _

theorem _root_.ArithmeticProofFramework.ResidueGeometry.stepBoundInProof_7 {δ : ℝ} (hδ : 0 < δ) (x : L2Filtration L) (a : ℝ) :
    (x.discretize δ 0 hδ).step a ≤ x.step a := x.anti (aLeAdd_3 hδ a)

theorem inlBound (h : StepCondition x R) {δ : ℝ} (hδ : 0 < δ) : StepCondition (x.discretize δ 0 hδ) (R + δ) := by
  refine ⟨h.stepEqTop_2 ?_, fun a ha => le_bot_iff.1 ((stepBoundInProof_7 hδ x a).trans (h.2 a (by linarith)).le)⟩
  have h₁ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((-(R + δ) - 0) / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h₁
  linarith

theorem rangeInlBound_2 (h : StepCondition x R) {δ : ℝ} (hδ : 0 < δ) : (range (x.discretize δ 0 hδ).step).Finite := by
  refine ((((finite_Icc ⌈-R / δ⌉ ⌊R / δ⌋).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [inlBoundEqStep]
  generalize ⌈(a - 0) / δ⌉ = k
  rcases lt_or_ge k ⌈-R / δ⌉ with h₁ | h₁
  · rw [Int.lt_ceil, lt_div_iff₀ hδ] at h₁
    exact .inr (.inl (h.stepEqTop_2 (by linarith)))
  rcases lt_or_ge ⌊R / δ⌋ k with h₂ | h₂
  · rw [Int.floor_lt, div_lt_iff₀ hδ] at h₂
    exact .inl (h.2 _ (by linarith))
  exact .inr (.inr ⟨k, ⟨h₁, h₂⟩, rfl⟩)

theorem matrixEqRange_2 (h : StepCondition x R) (hR : 0 ≤ R) (S : L) :
    conePairing x (ofLatticeElement S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  simp only [matrixIdentity_60 hR h.1 h.2, matrixIdentityEq, matrixIdentity_29]
  ring

end StepCondition

variable {L : Type*} [CompleteRankLattice L]

theorem intervalIntegrableGtStep (x : L2Filtration L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => RealValuedLattice.strictMonotoneLe (inf_le_inf_right S (x.anti h))

theorem intervalIntegrableGtStep_2 (x : L2Filtration L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => RealValuedLattice.strictMonotoneLe (x.anti h)

theorem stepBoundInProof_32 {x x' y y' : L2Filtration L} (hx : ∀ a, x.step a ≤ x'.step a) (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) :
    (x ⊞₂ y).step c ≤ (x' ⊞₂ y').step c := by
  rw [stepEqIcc, stepEqIcc]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx _) (hy _)

theorem stepLeDist_2 {x y : L2Filtration L} {R : ℝ} (hm : totalRank L = 1) (hR : 0 ≤ R) (hx : StepCondition x R)
    (hy : StepCondition y R) : ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have h := matrixLeDist (ofLatticeElement (⊤ : L)) y x
  have hn : radius (ofLatticeElement (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (valueNonneg _) zero_le_one, powIdentity_5, one_pow, ← hm, totalRank]
  rw [hn, one_mul, matrixIdentity _ y, matrixIdentity _ x, hx.matrixEqRange_2 hR, hy.matrixEqRange_2 hR] at h
  simp only [inf_top_eq] at h
  rw [intervalIntegral.integral_sub (intervalIntegrableGtStep_2 y _ _) (intervalIntegrableGtStep_2 x _ _)]
  linarith

theorem tendstoGeAtTop (x : L2Filtration L) : Tendsto (fun n : ℕ => x.truncate n) atTop (𝓝 x) := by
  have hsq : Tendsto (fun n : ℕ => ∫ a, (max (|a| - (n : ℝ≥0)) 0) ^ 2 ∂x.rankMeasure) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.rankMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (memLpInProof x).integrable_sq (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
    · rw [Real.norm_eq_abs, abs_sq, ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (NNReal.coe_nonneg _)) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [NNReal.coe_natCast, max_eq_right (sub_nonpos.2 hn)]
      simp
  simp only [← distEqMax, integral_zero] at hsq
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm] using hsq.sqrt

theorem continuousMatrix_3 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : X) : Continuous (conePairing x) := by
  unfold conePairing radius
  fun_prop

private theorem stepIdentity_99 (x : L2Filtration L) {A : ℝ≥0} {a : ℝ} (h : |a| < A) : (x.truncate A).step a = x.step a := by
  rw [abs_lt] at h
  rw [stepIdentity, ite_eq_right h.1.not_ge, ite_eq_left h.2.le]

private theorem stepIdentity_101 (y : L2Filtration L) {l a : ℝ} (h : l ≤ a) :
    ∫ c in l..a, val (y.step c ⊓ y.step a) = (a - l) * val (y.step a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => val (y.step a)) fun c hc => ?_]
  · simp
  · rw [uIcc_of_le h] at hc
    simp only [inf_eq_right.2 (y.anti hc.2)]

theorem stepLeMatrix (x : L2Filtration L) (a : ℝ) : a * val (x.step a) ≤ conePairing (ofLatticeElement (x.step a)) x := by
  refine ge_of_tendsto (((continuousMatrix_3 _).tendsto x).comp (tendstoGeAtTop x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.truncate n
  have hy : StepCondition y n := StepCondition.inlConditionLeDist n x
  have e : x.step a = y.step a := (stepIdentity_99 x (by simpa using hn)).symm
  have h₁ := stepIdentity_101 y ha.1.le
  have h₂ : 0 ≤ ∫ c in a..n, val (y.step c ⊓ y.step a) :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => padicValRatNonneg _
  rw [Function.comp, matrixIdentity, e, hy.matrixEqRange_2 n.cast_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrableGtStep y _ _ a) (intervalIntegrableGtStep y _ a _)]
  linarith

theorem matrixLeStep (x : L2Filtration L) (a : ℝ) :
    conePairing (ofLatticeElement ⊤) x - conePairing (ofLatticeElement (x.step a)) x ≤ a * (totalRank L - val (x.step a)) := by
  refine le_of_tendsto ((((continuousMatrix_3 _).sub (continuousMatrix_3 _)).tendsto x).comp (tendstoGeAtTop x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.truncate n
  have hy : StepCondition y n := StepCondition.inlConditionLeDist n x
  have e : x.step a = y.step a := (stepIdentity_99 x (by simpa using hn)).symm
  have h₁ := stepIdentity_101 y ha.1.le
  have h₂ : ∫ c in a..n, val (y.step c ⊓ y.step a) = ∫ c in a..n, val (y.step c ⊓ ⊤) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le ha.2.le] at hc
    simp only [inf_eq_left.2 (y.anti hc.1), inf_top_eq]
  have h₃ : ∫ c in -(n : ℝ)..a, val (y.step c ⊓ ⊤) ≤ (a + n) * totalRank L := by
    simpa using intervalIntegral.integral_mono_on ha.1.le (intervalIntegrableGtStep y ⊤ _ _)
      (intervalIntegrable_const (c := totalRank L)) fun _ _ => leTopOrdNonnegLe _
  rw [Function.comp, Pi.sub_apply, matrixIdentity, matrixIdentity _ y, e, hy.matrixEqRange_2 n.cast_nonneg, hy.matrixEqRange_2 n.cast_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrableGtStep y ⊤ _ a) (intervalIntegrableGtStep y ⊤ a _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrableGtStep y (y.step a) _ a) (intervalIntegrableGtStep y (y.step a) a _)]
  change _ - n * totalRank L - _ ≤ _
  linarith

end ArithmeticProofFramework.ResidueGeometry
