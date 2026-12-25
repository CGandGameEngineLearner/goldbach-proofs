module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.AdmConstMulLeft
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.OfBoundTransIsLittleOTheory
open TransIsBigOCeilLtAddOneTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {x x' : S.filterInProof_6} {y y' : ℕ → S.A.M.F}

theorem cBound_12 (h : S.InlCondition y x) (fin : ∀ i, S.A.IsFiniteStepGenerated (y' i)) {ρ : ℕ → ℕ} (lab : ∀ i, BinaryForms.IsIntegerStepWithin (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (isOpenMemTarget : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.InlCondition y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).firstMoment - (y' i).firstMoment) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (L2Filtration.subLeDist_2 (matrixIdentity_7 S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (fEqFilter S isOpenMemTarget))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, lamPos S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.valueNonneg_4 (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.IntegralIdentityLogCondition y' := ⟨fin, ⟨ρ, lab, hρ⟩, mean, bound⟩
  exact ⟨h.rootFilter adm isOpenMemTarget,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 adm).1 (height ε hε)⟩

theorem xIdentity_115 (h : S.InlCondition y x) (h' : S.InlCondition y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendstoGtDist h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))

theorem tendstoGtDist_3 (h : S.InlCondition y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lamInProof_5 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).truncate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, lab⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [lab, range, (h.tendstoGtDist rep).eventually_lt_const close] with i hb hn hi
  have tail := L2Filtration.distBound_53 (x := y i) (R := n i) (hb.lamInProof_2 hn).existsComputableEffectiveCase
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith

theorem existsLabRange (h : S.InlCondition y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.lamInProof_5 a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.InlCondition y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinaryForms.IsIntegerStepWithin (y' i) (n i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  have lab' := fun i => lowCeilLe (lab i) (n i)
  have main := cBound_12 h (fun i => (h.1.fin i).inlConditionLeDist (n i)) lab' hn (tendstoGtDist_3 h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), lamPos S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.negLeNegIntegralMonoLe (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, lab'⟩

variable (S) in
theorem lamEqFilter_4 :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.lamLeExp, oneBound_6 R] with i hi hJImpl
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)

theorem lamBound_51 (hx : x ∈ S.lamInProof) (h : S.InlCondition y x) :
    ∃ y', S.InlCondition y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, BinaryForms.IsIntegerStepWithin (y' i) (S.lam i ^ 2) := by
  refine existsLabRange h (lamEqFilter_4 S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((tendstoGtLam_2 S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem cBound_9 (h : S.InlCondition y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.lamInProof, ∃ y', S.InlCondition y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.InlCondition y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.IsFiniteStepGenerated (w i) ∧ BinaryForms.IsIntegerStepWithin (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', powDvdIdeal, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, coeffEqAeval, le, lab⟩ := lamBound_51 powDvdIdeal rep
    exact ⟨w, fun i => ⟨coeffEqAeval.1.fin i, lab i⟩, ((h.tendstoGtDist coeffEqAeval).eventually_lt_const close).and
      ((IndepCondition.IntegralIdentityLogCondition.tendstoBound_3 coeffEqAeval.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := tendstoBound_2 R.U R.hU _ small
  have evalEqZero_6 : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, cBound_12 h (fun i => (good _ i).1) (fun i => (good _ i).2) (lamEqFilter_4 S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) evalEqZero_6)
    fun ε hε => ?_⟩
  filter_upwards [diag, evalEqZero_6.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]

variable (S) in
theorem lipschitzWithInProof_6 (a : ℝ≥0) : LipschitzWith 1 (S.filterInProof_12 a) :=
  (separationQuotientUltrafilter.injectiveEqIsPushout _ 1 (S.lipschitzWithGtLam a) (S.existsFilter_2 a)).choose_spec.1

theorem xIdentity_56 {a : ℝ≥0} (h : S.InlCondition y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).truncate (a * S.lam i) = y i) : S.filterInProof_12 a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.inlConditionLeDist a
  refine xIdentity_115 rep (h.rootFilter rep.1 ?_)
  have bound := h.tendstoGtLam.2.2.add (tendstoGtLam_5 S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).shiftByNegFirstMoment).trans (by linarith)) (Nat.cast_nonneg _)

theorem xIdentity_65 {a a' : ℝ≥0} (h : x ∈ S.lamInProof_5 a) (ha : a + 1 ≤ a') : S.filterInProof_12 a' x = x := by
  obtain ⟨y, rep, lab⟩ := h
  refine xIdentity_56 rep ?_
  filter_upwards [lab, lamBound_3 S] with i hi h₁
  refine L2Filtration.LowStepFtopData.lamIdentity_2 (hi.existsComputableEffectiveCase.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith

end ArithmeticProofFramework.Ultralimits.OfBoundTransIsLittleOTheory
