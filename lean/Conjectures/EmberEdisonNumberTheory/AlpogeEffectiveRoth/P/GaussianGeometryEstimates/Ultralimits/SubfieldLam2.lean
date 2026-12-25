module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.SubfieldLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory
open TransIsBigOCeilLtAddOneTheory

variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {T : ℕ → MetricSpaceCountablePolynomialDep S.A}

private theorem tendstoGtDist (p q : submoduleInProof_22 S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (separationQuotientUltrafilter.mk p) (separationQuotientUltrafilter.mk q))) :=
  (separationQuotientUltrafilter.tendstoGtDist p q).congr fun i => lamIdentity_14 S i _

private theorem inlConditionIdentity_3 (x : S.X) : ∃ y : lamSubmodule_3 S, S.InlCondition y.val x.1 ∧ x.1 = separationQuotientUltrafilter.mk y := by
  obtain ⟨adm, b, e⟩ := S.inlConditionRep x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩

private theorem existsLamSubmodule (g : ProjectiveVarietiesImpl) (x : S.X) :
    ∃ y y' : lamSubmodule_3 S, x.1 = separationQuotientUltrafilter.mk y ∧ (g • x).1 = separationQuotientUltrafilter.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := inlConditionIdentity_3 x
  obtain ⟨-, b, e'⟩ := (rep.valuationStrictBound g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩

private theorem tendstoGtMatrix_18 {x z : S.filterInProof_6} {y y'} (h : S.InlCondition y x) (h' : S.InlCondition y' z) :
    Tendsto (fun i => RadialMetricAction.conePairing (y i).shiftByNegFirstMoment (y' i).shiftByNegFirstMoment / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (RadialMetricAction.conePairing x z)) := by
  have lim := (h.tendstoGtLim h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [L2Filtration.matrixIdentity_23 (matrixIdentity_7 S.A), sub_div, div_mul_div_comm, ← sq]

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ModelCondition)
include H

private theorem subfieldIdentity_30 (g : ProjectiveVarietiesImpl) (x : S.X) : subfieldInProof_6 H (g • x).1 = g • subfieldInProof_6 H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := existsLamSubmodule g x
  rw [e, e', subfieldEqSubmodule, subfieldEqSubmodule, subfieldIdentityEq]
  exact separationQuotientUltrafilter.mk_congrImpl (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.subgroupEquiv_5 _ _))

private theorem distIdentity_140 (x : S.X) : dist (subfieldInProof_6 H x.1) (subfieldInProof_6 H 0) = RadialMetricAction.radius x.1 := by
  obtain ⟨y, rep, e⟩ := inlConditionIdentity_3 x
  refine tendsto_nhds_unique ?_ rep.tendstoGtLam.2.1
  rw [e, subfieldEqSubmodule, subfieldEqSubmodule_2]
  exact (tendstoGtDist _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.hDistIdentity_3 _))

private theorem distProj (x : S.filterInProof_6) : IsCompleteCAT0.IsGeodesicallyConcave (lamInProof_26 x : subfieldInProof_3 S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 q
  obtain ⟨m, hm⟩ := separationQuotientUltrafilter.distBound_37 p q ht
  rw [separationQuotientUltrafilter.pIdentitySurjectiveEq p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendstoGtLam_12 H y p).const_mul _).add ((tendstoGtLam_12 H y q).const_mul _))
    (tendstoGtLam_12 H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.distSubZero _ _ _ t ht) (sq_nonneg _)

private theorem lamEqZero (x : S.filterInProof_6) : lamInProof_26 x (subfieldInProof_6 H 0) = 0 := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  rw [subfieldEqSubmodule_2]
  refine tendsto_nhds_unique (tendstoGtLam_12 H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [submoduleInProof_22.algebraMapIdentity, hi.valueEqZero_54, zero_div]

private theorem tendstoLimUnderEqGe (t : ℝ≥0) (x : S.filterInProof_6) (p : subfieldInProof_3 S T) : lamInProof_26 (t • x) p = t * lamInProof_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  rw [separationQuotientUltrafilter.subfieldIdentityEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ p) (((tendstoGtLam_12 H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [separationQuotientUltrafilter.distTendstoNhdsUnique, hi.natAbsEqMul, mul_div_assoc]

private theorem lamIdentity_55 (g : ProjectiveVarietiesImpl) (x : S.X) (p : subfieldInProof_3 S T) : lamInProof_26 (g • x).1 (g • p) = lamInProof_26 x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := existsLamSubmodule g x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  rw [e, e', subfieldIdentityEq]
  refine tendsto_nhds_unique (tendstoGtLam_12 H _ _) ((tendstoGtLam_12 H y p).congr' (H.mono fun i hi => ?_))
  simp only [submoduleInProof_22.valuationStrictBound, hy, hi.subgroupEquiv_6]

private theorem lamLeDist (x z : S.filterInProof_6) (p q : subfieldInProof_3 S T) :
    (lamInProof_26 x p - lamInProof_26 z p) - (lamInProof_26 x q - lamInProof_26 z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨y', rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 z
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 q
  refine le_of_tendsto_of_tendsto (((tendstoGtLam_12 H y p).sub (tendstoGtLam_12 H y' p)).sub
    ((tendstoGtLam_12 H y q).sub (tendstoGtLam_12 H y' q))) ((separationQuotientUltrafilter.tendstoGtDist y y').mul (tendstoGtDist p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, lamIdentity_14, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.subLeDist_3 _ _ _ _) (sq_nonneg _)

private theorem matrixLeLam_2 (x z : S.X) : RadialMetricAction.conePairing x.1 z.1 ≤ lamInProof_26 x.1 (subfieldInProof_6 H z.1) := by
  obtain ⟨y, rep, e⟩ := inlConditionIdentity_3 x
  obtain ⟨y', coeffEqAeval, e'⟩ := inlConditionIdentity_3 z
  refine le_of_tendsto_of_tendsto (tendstoGtMatrix_18 rep coeffEqAeval) (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', subfieldEqSubmodule]
    exact tendstoGtLam_12 H y (submoduleInProof_208 H y')
  · exact div_le_div_of_nonneg_right (hi.matrixBound_9 _ _) (sq_nonneg _)

private theorem distBound_124 (x : S.filterInProof_6) (p : subfieldInProof_3 S T) :
    dist p (subfieldInProof_6 H x) ^ 2 ≤ dist p (subfieldInProof_6 H 0) ^ 2 + RadialMetricAction.radius x ^ 2 - 2 * lamInProof_26 x p := by
  obtain ⟨y, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 x
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  rw [subfieldEqSubmodule, subfieldEqSubmodule_2]
  refine le_of_tendsto_of_tendsto ((tendstoGtDist p _).pow 2) ((((tendstoGtDist p submoduleInProof_22.algebraMapIdentity).pow 2).add
    ((separationQuotientUltrafilter.tendstoGtLam y).pow 2)).sub ((tendstoGtLam_12 H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [lamIdentity_14, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.hDistBound_4 _ _) (sq_nonneg _)

theorem subfieldLam_2 : (subfieldLam H).ModelCondition where
  subgroupEquiv_5 := subfieldIdentity_30 H
  hDistBound x y := ((subfieldIdentity_4 H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  hDistIdentity_3 := distIdentity_140 H
  distSubZero x := distProj H x.1
  valueEqZero_54 x := lamEqZero H x.1
  natAbsEqMul t x := tendstoLimUnderEqGe H t x.1
  subgroupEquiv_6 := lamIdentity_55 H
  subLeDist_3 x y := lamLeDist H x.1 y.1
  matrixBound_9 := matrixLeLam_2 H
  hDistBound_4 x := distBound_124 H x.1

end ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory
