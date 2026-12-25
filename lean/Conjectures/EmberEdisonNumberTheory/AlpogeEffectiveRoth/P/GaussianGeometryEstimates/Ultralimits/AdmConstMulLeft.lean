module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.IndepCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.PairwiseGtDisjoint
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits

open RadialMetricAction TransIsBigOCeilLtAddOneTheory
namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R)
abbrev filterInProof_6 := ArithmeticProofFramework.Ultralimits.filterInProof_6 R S.lam S.A
abbrev IntegralIdentityLogCondition := ArithmeticProofFramework.Ultralimits.IntegralIdentityLogCondition S.d R S.lam
abbrev InlCondition := ArithmeticProofFramework.Ultralimits.InlCondition S.d R S.lam
abbrev lamInProof_5 := ArithmeticProofFramework.Ultralimits.lamInProof_5 S.d R S.lam
abbrev lamInProof := ArithmeticProofFramework.Ultralimits.lamInProof S.d R S.lam
abbrev sInfInlCondition := ArithmeticProofFramework.Ultralimits.sInfInlCondition S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := ultralimit R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem lipschitzWithGt (g : ProjectiveVarietiesImpl) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.toGaussianGeometry.isometryInProof_2 (g i)).lipschitzWith
theorem existsFilter (g : ProjectiveVarietiesImpl) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.existsFilter, dist_self, mul_zero]⟩
def filterInProof_13 (g : ProjectiveVarietiesImpl) : S.filterInProof_6 → S.filterInProof_6 := (separationQuotientUltrafilter.injectiveEqIsPushout (fun i y => g i • y) 1 (S.lipschitzWithGt g) (S.existsFilter g)).choose
theorem lipschitzWithGtLam (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.truncate (a * S.lam i)).shiftByNegFirstMoment :=
  .of_dist_le_mul fun y z => (L2Filtration.distBound_2 (matrixIdentity_7 S.A) _ _).trans ((L2Filtration.lipschitzWithGtLam _).dist_le_mul y z)
theorem existsFilter_2 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).truncate (a * S.lam i)).shiftByNegFirstMoment) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [TransIsBigOCeilLtAddOneTheory.existsFilter_2, L2Filtration.valueEqZero_42, dist_self, mul_zero]⟩
def filterInProof_12 (a : ℝ≥0) : S.filterInProof_6 → S.filterInProof_6 :=
  (separationQuotientUltrafilter.injectiveEqIsPushout (fun i y => (y.truncate (a * S.lam i)).shiftByNegFirstMoment) 1 (S.lipschitzWithGtLam a) (S.existsFilter_2 a)).choose

private abbrev submoduleInProof_22 := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem lipschitzWithFilter (g : ProjectiveVarietiesImpl) : LipschitzWith 1 (S.filterInProof_13 g) :=
  (separationQuotientUltrafilter.injectiveEqIsPushout _ 1 (S.lipschitzWithGt g) (S.existsFilter g)).choose_spec.1

private def submoduleInProof_22.map {S : IndepCondition R} (f : ℕ → S.A.M.F → S.A.M.F) (evalBoundInProof : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.submoduleInProof_22) : S.submoduleInProof_22 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (evalBoundInProof i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def submoduleInProof_22.valuationStrictBound {S : IndepCondition R} (g : ProjectiveVarietiesImpl) : S.submoduleInProof_22 → S.submoduleInProof_22 :=
  submoduleInProof_22.map (fun i y => g i • y) (S.lipschitzWithGt g) fun i => S.A.toGaussianGeometry.existsFilter (g i)
private def submoduleInProof_22.inlConditionLeDist {S : IndepCondition R} (a : ℝ≥0) : S.submoduleInProof_22 → S.submoduleInProof_22 :=
  submoduleInProof_22.map (fun i y => (y.truncate (a * S.lam i)).shiftByNegFirstMoment) (S.lipschitzWithGtLam a) fun i => by rw [TransIsBigOCeilLtAddOneTheory.existsFilter_2, L2Filtration.valueEqZero_42]

private theorem filterIdentity_29 (g : ProjectiveVarietiesImpl) (p : S.submoduleInProof_22) : S.filterInProof_13 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valuationStrictBound g) :=
  (separationQuotientUltrafilter.injectiveEqIsPushout _ 1 (S.lipschitzWithGt g) (S.existsFilter g)).choose_spec.2 p _ fun _ => rfl
private theorem filterIdentity_20 (a : ℝ≥0) (p : S.submoduleInProof_22) : S.filterInProof_12 a (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.inlConditionLeDist a) :=
  (separationQuotientUltrafilter.injectiveEqIsPushout _ 1 (S.lipschitzWithGtLam a) (S.existsFilter_2 a)).choose_spec.2 p _ fun _ => rfl

variable {S} {x z : S.filterInProof_6} {y y' : ℕ → S.A.M.F}
private theorem submoduleInProof_22.tendstoGtDist (p q : S.submoduleInProof_22) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) :=
  (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamIdentity_14 S i _

private theorem submoduleInProof_22.rep (p : S.submoduleInProof_22) (h : S.IntegralIdentityLogCondition y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.InlCondition y (separationQuotientUltrafilter.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, separationQuotientUltrafilter.mk_eq_mkImpl.2 (e.congr fun i => (lamIdentity_14 S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [lamIdentity_14] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁

private theorem filterIdentity_32 (h : (fun i => (y i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).firstMoment - (y' i).firstMoment) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (L2Filtration.subLeDist_2 (matrixIdentity_7 S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (fEqFilter S e))

private theorem tendstoGtDist_6 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  tendstoGtLam_5 S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)

private theorem IntegralIdentityLogCondition.filterIdentity_10 (h : S.IntegralIdentityLogCondition y) (fin : ∀ i, S.A.IsFiniteStepGenerated (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.valueNonneg_4 (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)

theorem InlCondition.tendstoGtDist (h : S.InlCondition y x) (h' : S.InlCondition y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact submoduleInProof_22.tendstoGtDist ⟨y, b⟩ ⟨y', b'⟩
theorem InlCondition.tendstoGtLim (h : S.InlCondition y x) (h' : S.InlCondition y' z) :
    Tendsto (fun i => RadialMetricAction.conePairing (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RadialMetricAction.conePairing x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (separationQuotientUltrafilter.tendstoGtLim ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem InlCondition.tendstoGtLam (h : S.InlCondition y x) :
    Tendsto (fun i => RadialMetricAction.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (RadialMetricAction.radius x)) ∧
    Tendsto (fun i => RadialMetricAction.radius (y i).shiftByNegFirstMoment / S.lam i) (R.U : Filter ℕ) (𝓝 (RadialMetricAction.radius x)) ∧
    Tendsto (fun i => dist (y i) (y i).shiftByNegFirstMoment / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).shiftByNegFirstMoment / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [distIdentity_7 (matrixIdentity_7 S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have fueterPolyaConjectureStatement : Tendsto (fun i => RadialMetricAction.radius (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (RadialMetricAction.radius x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (separationQuotientUltrafilter.tendstoGtLam ⟨y, b⟩).congr fun i => lamIdentity_14 S i _
  refine ⟨fueterPolyaConjectureStatement, fueterPolyaConjectureStatement.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
theorem IntegralIdentityLogCondition.tendstoBound_3 (h : S.IntegralIdentityLogCondition y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := filterLeC_2 S h.height
  have lim := tendstoTendstoGt R.U hC
  exact ⟨lim, ge_of_tendsto lim ((lamPos S).mono fun i hi => div_nonneg (S.d.valueNonneg_4 (h.fin i)) hi.le)⟩
theorem IntegralIdentityLogCondition.idealBound_2 (h : S.IntegralIdentityLogCondition y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), RadialMetricAction.radius (y i) ≤ C * S.lam i) :
    ∃ x, S.InlCondition y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, lamBound_3 S] with i hi h₁
  rwa [lamIdentity_14, div_le_iff₀ (by linarith)]
theorem InlCondition.rootFilter (h : S.InlCondition y x) (h' : S.IntegralIdentityLogCondition y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.InlCondition y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact submoduleInProof_22.rep ⟨y, b⟩ h' e
theorem supportMonomialIdentity (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.IntegralIdentityLogCondition y' ∧ (∀ i, BinaryForms.IsIntegerStepWithin (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.IsFiniteStepGenerated (y i) ∧ BinaryForms.IsIntegerStepWithin (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.IsFiniteStepGenerated (y' i) ∧ BinaryForms.IsIntegerStepWithin (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.aevalIff, BinaryForms.IsIntegerStepWithin.aevalIff.lamInProof_2 (Nat.zero_le _)⟩]
  have statement_eq_proof_type : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (statement_eq_proof_type.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (statement_eq_proof_type.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, statement_eq_proof_type⟩
private theorem IntegralIdentityLogCondition.heightLogHeight (h : S.IntegralIdentityLogCondition y) (h' : S.IntegralIdentityLogCondition y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.tendstoBound_3.1 (h.tendstoBound_3.1.const_mul t) ((lamPos S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)

theorem repEqZero_2 : S.InlCondition (fun _ => 0) 0 :=
  ⟨⟨fun _ => .aevalIff, ⟨fun _ => 0, fun _ => .aevalIff, filterIdentity_5 R _⟩,
    by simpa only [L2Filtration.valueEqZero_6] using isLittleO_zero _ _,
    by simpa only [S.d.depEqOne] using isBigO_zero _ _⟩, _, separationQuotientUltrafilter.constIdentity_2⟩
private theorem IntegralIdentityLogCondition.box (h : S.IntegralIdentityLogCondition y) (h' : S.IntegralIdentityLogCondition y') :
    S.IntegralIdentityLogCondition (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, hρ⟩ := h.range
  obtain ⟨ρ', lab', hLamBound_4⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add hLamBound_4).add (filterIdentity_5 R _)
  have powLeAdd := (powEqFilter S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (y i ⊞₂ y' i) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    logBound_70 S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((lab i).lamInProof_2 (by omega))
      ((lab' i).lamInProof_2 (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.IntegralIdentityLogCondition fun i => y i ⊞₂ y' i := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (lab i).castAddBox (lab' i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add hLamBound_4
    · simpa only [L2Filtration.addIdentity] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add powLeAdd.isBigO)
      exact (Real.norm_of_nonneg (S.d.valueNonneg_4 (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.tendstoBound_3.1.add h'.tendstoBound_3.1).add powLeAdd.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.tendstoBound_3.1 lim ((lamPos S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem InlCondition.box (h : S.InlCondition y x) (h' : S.InlCondition y' z) :
    S.InlCondition (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨hMulVecLinIdentity, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := separationQuotientUltrafilter.existsDistBoundBox (⟨y, b⟩ : S.submoduleInProof_22) ⟨y', b'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext e
  exact ⟨⟨(IntegralIdentityLogCondition.box adm hMulVecLinIdentity).1, hw, sum⟩, (IntegralIdentityLogCondition.box adm hMulVecLinIdentity).2⟩
theorem InlCondition.smul (h : S.InlCondition y x) (t : ℝ≥0) : ∃ y', S.InlCondition y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, BinaryForms.IsIntegerStepWithin (y i) ρ → BinaryForms.IsIntegerStepWithin (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD isOpenMemTarget lab using fun i => existsAlgebraMapRange S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtDist_6 (.of_forall fun i => (dist_comm _ _).trans_le (isOpenMemTarget i))
  have hMulVecLinIdentity : S.IntegralIdentityLogCondition y' :=
    ⟨fin, ⟨_, fun i => lab i _ (hy i), addEqFilter (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      filterIdentity_32 (by simpa only [L2Filtration.mulIdentity_2] using adm.mean.const_mul_left t) e, IntegralIdentityLogCondition.filterIdentity_10 adm fin hD⟩
  exact ⟨y', submoduleInProof_22.rep (separationQuotientUltrafilter.distTendstoNhdsUnique t ⟨y, b⟩) hMulVecLinIdentity e, IntegralIdentityLogCondition.heightLogHeight adm hMulVecLinIdentity hD, isOpenMemTarget, lab⟩
theorem InlCondition.valuationStrictBound (h : S.InlCondition y x) (g : ProjectiveVarietiesImpl) :
    S.InlCondition (fun i => g i • y i) (S.filterInProof_13 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.actNatAbsEq (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).valuationStrictBound _, ⟨ρ, fun i => mapTopMapBot (hy i) _, hρ⟩, ?_, ?_⟩, _, S.filterIdentity_29 g ⟨y, b⟩⟩, ?_⟩
  · simpa only [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.subgroupEquivMatrixEq] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem InlCondition.inlConditionLeDist (h : S.InlCondition y x) (a : ℝ≥0) : ∃ y', S.InlCondition y' (S.filterInProof_12 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).truncate (a * S.lam i)).shiftByNegFirstMoment) ≤ 3) ∧
    ∀ i, BinaryForms.IsIntegerStepWithin (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD isOpenMemTarget lab using fun i => distBound_29 S.d (adm.fin i) (hy i) (a * S.lam i)
  have lab' : ∀ i, BinaryForms.IsIntegerStepWithin (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using lab i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).truncate (a * S.lam i)).shiftByNegFirstMoment (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    tendstoGtDist_6 (.of_forall fun i => (dist_comm _ _).trans_le (isOpenMemTarget i))
  have hMulVecLinIdentity : S.IntegralIdentityLogCondition y' :=
    ⟨fin, ⟨_, lab', addEqFilter (fun i => by positivity) ((lamEqFilter S).const_mul_left _) 0⟩,
      filterIdentity_32 (by simpa only [L2Filtration.valueEqZero_13 (matrixIdentity_7 S.A)] using isLittleO_zero _ _) e,
      IntegralIdentityLogCondition.filterIdentity_10 adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ IntegralIdentityLogCondition.heightLogHeight adm hMulVecLinIdentity hD', fun i => (isOpenMemTarget i).trans (by norm_num), lab'⟩
  rw [S.filterIdentity_20 a ⟨y, b⟩]
  exact submoduleInProof_22.rep _ hMulVecLinIdentity e

theorem lamInProof_5.powDvdIdeal {a} (h : x ∈ S.lamInProof_5 a) : x ∈ S.lamInProof :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem lamInProof_5.mono {a a'} (h : x ∈ S.lamInProof_5 a) (ha : a ≤ a') : x ∈ S.lamInProof_5 a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.lamInProof_2 (Nat.ceil_mono (by gcongr))⟩
theorem lamInProof_5.smul {a} (h : x ∈ S.lamInProof_5 a) (t : ℝ≥0) : t • x ∈ S.lamInProof_5 (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeffEqAeval, -, -, lab⟩ := InlCondition.smul rep t
  obtain ⟨ρ, hy', -⟩ := coeffEqAeval.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).truncate (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendstoGtDist_6 (c := t + 2) (hy.mono fun i hi => ?_)
    have move := distLeSub (matrixIdentity_7 S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [lamIdentity_2 (lab i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (coeffEqAeval.1.fin i).inlConditionLeDist (n i)
  have lab' := fun i => lowCeilLe (hy' i) (n i)
  refine ⟨fun i => (y' i).truncate (n i), coeffEqAeval.rootFilter ⟨fin, ⟨n, lab', ?_⟩, filterIdentity_32 coeffEqAeval.1.mean e, ?_⟩ e,
    .of_forall lab'⟩
  · exact addEqFilter (fun i => by positivity) ((lamEqFilter S).const_mul_left _) 0
  · exact IntegralIdentityLogCondition.filterIdentity_10 coeffEqAeval.1 fin fun i => (S.d.negLeNegIntegralMonoLe (coeffEqAeval.1.fin i) _).trans_eq (one_mul _).symm
private theorem lamInProof_5.box {a a'} (h : x ∈ S.lamInProof_5 a) (h' : z ∈ S.lamInProof_5 a') : x ⊞₂ z ∈ S.lamInProof_5 (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', coeffEqAeval, hy'⟩ := h'
  refine ⟨_, (InlCondition.box rep coeffEqAeval).1, ?_⟩
  filter_upwards [hy, hy', lamBound_3 S] with i hi hi' h₁
  refine (hi.castAddBox hi').lamInProof_2 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem lamInProof_5.valuationStrictBound {a} (h : x ∈ S.lamInProof_5 a) (g : ProjectiveVarietiesImpl) : S.filterInProof_13 g x ∈ S.lamInProof_5 a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (InlCondition.valuationStrictBound rep g).1, hy.mono fun i hi => mapTopMapBot hi (g i)⟩
private theorem InlCondition.filterMemLam (h : S.InlCondition y x) (a : ℝ≥0) : S.filterInProof_12 a x ∈ S.lamInProof_5 (2 * a) := by
  obtain ⟨y', rep, -, -, lab⟩ := h.inlConditionLeDist a
  exact ⟨y', rep, .of_forall lab⟩
theorem InlCondition.powDvdIdeal (h : S.InlCondition y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).truncate (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.lamInProof := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.filterInProof_12 a x, Set.mem_iUnion.2 ⟨_, h.filterMemLam a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.tendstoGtLam.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.filterIdentity_20 a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (submoduleInProof_22.tendstoGtDist _ _) bound ?_
  filter_upwards [ha, lamBound_3 S] with i hi h₁
  have triImpl := dist_triangle (y i) (y i).shiftByNegFirstMoment ((y i).truncate (a * S.lam i)).shiftByNegFirstMoment
  have short := L2Filtration.distBound_2 (matrixIdentity_7 S.A) (y i) ((y i).truncate (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (triImpl.trans (by linarith)) (Nat.cast_nonneg _)
private theorem coeffMapToIntAlgHom {f : S.filterInProof_6 → S.filterInProof_6} (hf : Continuous f) (rep : ∀ y x, S.InlCondition y x → ∃ y', S.InlCondition y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.lamInProof_5 a, ∃ a', f x ∈ S.lamInProof_5 a') : ∀ x ∈ S.lamInProof, f x ∈ S.lamInProof := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem filterMemLam_2 : (0 : S.filterInProof_6) ∈ S.lamInProof :=
  lamInProof_5.powDvdIdeal (a := 0) ⟨_, repEqZero_2, .of_forall fun _ => BinaryForms.IsIntegerStepWithin.aevalIff.lamInProof_2 (Nat.zero_le _)⟩
theorem lamMembership_2 (t : ℝ≥0) : ∀ x ∈ S.lamInProof, t • x ∈ S.lamInProof :=
  coeffMapToIntAlgHom (LipschitzWith.of_dist_le_mul fun x z => (RadialMetricAction.distIdentity t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, lamInProof_5.smul h t⟩
theorem lamGtRange : ∀ x ∈ S.lamInProof, ∀ z ∈ S.lamInProof, x ⊞₂ z ∈ S.lamInProof := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (InlCondition.box hy hy').1⟩, map_mem_closure₂ continuousGt hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, lamInProof_5.box ha ha'⟩
theorem filterMemLam_3 (g : ProjectiveVarietiesImpl) : ∀ x ∈ S.lamInProof, S.filterInProof_13 g x ∈ S.lamInProof :=
  coeffMapToIntAlgHom (S.lipschitzWithFilter g).continuous (fun _ _ h => ⟨_, (h.valuationStrictBound g).1⟩) fun a _ h => ⟨a, lamInProof_5.valuationStrictBound h g⟩
theorem filterMemLam (a : ℝ≥0) : ∀ x ∈ S.lamInProof, S.filterInProof_12 a x ∈ S.lamInProof_5 (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => InlCondition.filterMemLam hy a
theorem filterEqX (x : S.filterInProof_6) : S.filterInProof_13 1 x = x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  exact (S.filterIdentity_29 1 p).trans (separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => one_smul _ (p.val i)))
theorem filterIdentity_13 (g h : ProjectiveVarietiesImpl) (x : S.filterInProof_6) : S.filterInProof_13 (g * h) x = S.filterInProof_13 g (S.filterInProof_13 h x) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  rw [S.filterIdentity_29, S.filterIdentity_29, S.filterIdentity_29]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem filterIdentity_18 (g : ProjectiveVarietiesImpl) (x z : S.filterInProof_6) : S.filterInProof_13 g (x ⊞₂ z) = S.filterInProof_13 g x ⊞₂ S.filterInProof_13 g z := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 z
  obtain ⟨w, hw, sum⟩ := separationQuotientUltrafilter.existsDistBoundBox p q
  obtain ⟨w', hw', sum'⟩ := separationQuotientUltrafilter.existsDistBoundBox (submoduleInProof_22.valuationStrictBound g p) (submoduleInProof_22.valuationStrictBound g q)
  rw [sum, S.filterIdentity_29, S.filterIdentity_29, S.filterIdentity_29, sum']
  refine separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.toGaussianGeometry.subgroupEquivNatAbsEq_2 (g i) _ _)
theorem filterIdentity_7 (g : ProjectiveVarietiesImpl) (t : ℝ≥0) (x : S.filterInProof_6) : S.filterInProof_13 g (t • x) = t • S.filterInProof_13 g x := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  rw [separationQuotientUltrafilter.subfieldIdentityEq, S.filterIdentity_29, S.filterIdentity_29, separationQuotientUltrafilter.subfieldIdentityEq]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => S.A.toGaussianGeometry.subgroupEquivNatAbsEq (g i) t (p.val i))
theorem matrixIdentity_389 (g : ProjectiveVarietiesImpl) (x z : S.filterInProof_6) : RadialMetricAction.conePairing (S.filterInProof_13 g x) (S.filterInProof_13 g z) = RadialMetricAction.conePairing x z := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 z
  rw [S.filterIdentity_29, S.filterIdentity_29]
  refine tendsto_nhds_unique (separationQuotientUltrafilter.tendstoGtLim _ _) ((separationQuotientUltrafilter.tendstoGtLim p q).congr fun i => ?_)
  exact congrArg _ (S.A.toGaussianGeometry.matrixIdentity_34 (g i) (p.val i) (q.val i)).symm
end IndepCondition

end ArithmeticProofFramework.Ultralimits
