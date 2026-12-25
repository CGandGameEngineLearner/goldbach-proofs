module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.StepBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

set_option linter.unusedSectionVars false in
theorem leIInfSubLe {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v, D'.z v = d.mapFiltration (D.z v)) (e : ℕ) : d.app _ (D.sections e) ≤ D'.sections e := by
  refine le_iInf (α := N.Sub _) fun v => ((d.app _).mono (iInf_le (α := M.Sub _) _ v)).trans ?_
  have unit : IsUnit (symPowMatrix (D.g v) e).det := (matrixNeZero_2 (D.det v) e).isUnit
  rw [d.subSubmoduleSystemEq (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), hg, hR, hz]
  exact SubmoduleSystem.Sub.monoIdentity _ (le_iInf (α := N.Sub _) fun j =>
    ((d.app _).mono (iInf_le (α := M.Sub _) _ j)).trans (d.le_comap _ _))
namespace Data
variable (D : Data M k)
theorem stepIdentity_4 (p : K × K) (a : ℝ) : (D.saturatedFiltration.fiber p).step a = (D.saturatedHull (D.sectionCoeffCountAt a)).fiber p := rfl
private theorem stepEqAdd_2 (p : K × K) (j : ℕ) : (D.saturatedFiltration.fiber p).step (D.sumR - j) = (D.saturatedHull (j + 1)).fiber p := by
  rw [stepIdentity_4, AntiSumRangeSuccTheory.comapDistinctEqAdd]
theorem stepIdentityUnusedVariablesEq {p : K × K} (hp : D.subalgebraMvPolynomial p) : D.saturatedFiltration.fiber p = D.ringHomBound p :=
  L2Filtration.ext (funext fun a => by rw [stepIdentity_4, D.isSaturatedIdentity_2 _ hp, D.stepEqComapDistinct hp])
set_option linter.unusedVariables false in
theorem onePointInfty {p : K × K} (hp : p ≠ 0) : IsIntegerStepWithin (D.saturatedFiltration.fiber p) D.sumR := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · simp only [stepIdentity_4, sectionCoeffCountAt, Int.ceil_intCast]
  · have := D.stepEqAdd_2 p (2 * D.sumR)
    rwa [AntiSumRangeSuccTheory.isSaturatedEqConst_2 D (Nat.lt_succ_self _), SaturatedFamily.constEqS,
      show (D.sumR - (2 * D.sumR : ℕ) : ℝ) = -D.sumR by push_cast; ring] at this
  · have : D.sectionCoeffCountAt (D.sumR + 1) = 0 := by
      rw [sectionCoeffCountAt, Int.ceil_add_one, Int.ceil_natCast]
      omega
    rw [stepIdentity_4, this, AntiSumRangeSuccTheory.isSaturatedEqConst, SaturatedFamily.constEqS]
theorem rangeIdentity_12 {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (D.sections e) = ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) := by
  have botValBotGt : ∀ j, D.matrixZMod (j + 1) = FiniteMassSubmoduleSystem.rank (D.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (D.sections j) := fun _ => rfl
  simp only [stepEqAdd_2, SaturatedFamily.tendstoNhdsUniqueEq _ hp, isSaturatedEqMatrixZMod, botValBotGt]
  rw [Finset.sum_range_sub fun e => FiniteMassSubmoduleSystem.rank (D.sections e), ValCastSuccValSuccTheory.valueEqZero_77, sub_zero]
theorem sumIdentity_3 {p : K × K} (hp : p ≠ 0) : (D.saturatedFiltration.fiber p).firstMoment = ∑ v, (D.z v).firstMoment := by
  have hermite := D.addEqSum_2 0
  rw [zero_add, D.rangeIdentity_12 hp, ← (D.onePointInfty hp).addEqRange, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Nat.cast_sum, Nat.cast_zero, zero_mul, zero_add] at hermite
  exact add_right_cancel hermite
theorem rangeEqSum {p : K × K} (hp : p ≠ 0) : ∑ e ∈ Finset.range (2 * D.sumR), FiniteMassSubmoduleSystem.rank (D.sections (e + 1)) =
    (radius (D.saturatedFiltration.fiber p) ^ 2 + (2 * D.sumR + 1) * ∑ v, (D.z v).firstMoment + D.sumR * (D.sumR + 1) * M.mass) / 2 := by
  have first := (D.onePointInfty hp).addEqRange
  have split : 2 * ∑ j ∈ Finset.range (2 * D.sumR), ((2 * D.sumR : ℕ) - j : ℝ) * FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) =
      ∑ j ∈ Finset.range (2 * D.sumR), (2 * (D.sumR - j : ℝ) - 1) * FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) +
        (2 * D.sumR + 1) * ∑ j ∈ Finset.range (2 * D.sumR), FiniteMassSubmoduleSystem.rank ((D.saturatedFiltration.fiber p).step (D.sumR - j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  simp only [D.rangeIdentity_12 hp, AntiSumRangeSuccTheory.rangeIdentity_48]
  rw [(D.onePointInfty hp).powEqFinrank, ← D.sumIdentity_3 hp]
  linear_combination split / 2 - (2 * D.sumR + 1) / 2 * first
set_option linter.unusedSectionVars false in
theorem tendstoGt_34 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : Tendsto
    (fun e : ℕ => FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e) - (e - D.sumR) * 𝔟.rank) atTop (𝓝 (D.matrixInProof_240 𝔟)) := by
  have matrixNeZero := 𝔟.tendstoGt_5 D.g D.det D.pairwise_point_ne (fun v => 2 * D.R v) fun v => mulEqPrime (D.z v) (D.R v)
  have lim := (matrixNeZero.sub h.tendstoGtAtTop_5).sub_const (D.sumR * 𝔟.rank)
  rw [← tendsto_add_atTop_iff_nat (∑ v, 2 * D.R v)]
  convert lim using 2 with e
  · rw [comapSubmoduleIdentity_11, ← Finset.mul_sum, sumR]
    push_cast
    ring
  · simp only [matrixInProof_240, SaturatedFamily.matrixLimUnder, sumR, Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum]
    ring
theorem leOfTendstoTendstoGtLe {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) {p : K × K} (hp : p ≠ 0) :
    D.matrixInProof_240 𝔟 ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.fiber p)) (D.saturatedFiltration.fiber p) := by
  refine le_of_tendsto (D.tendstoGt_34 h) ((eventually_ge_atTop (2 * D.sumR)).mono fun e he => ?_)
  have cardBound_2 := AntiSumRangeSuccTheory.matrixEqRange_5 (D.onePointInfty hp) (𝔟.fiber p) he
  simp only [stepEqAdd_2, 𝔟.tendstoNhdsUniqueEq hp] at cardBound_2
  linarith [AntiSumRangeSuccTheory.rangeIsSaturated D 𝔟 hp e]
private theorem matrixZModIdentity_29 (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    conePairing (L2Filtration.ofLatticeElement ((D.saturatedHull e).fiber p)) (D.saturatedFiltration.fiber p) = FiniteMassSubmoduleSystem.rank (D.sections e) - (e - D.sumR) * D.matrixZMod e := by
  have cardBound_2 := AntiSumRangeSuccTheory.matrixEqRange_5 (D.onePointInfty hp) ((D.saturatedHull e).fiber p) (Nat.le_add_left (2 * D.sumR) e)
  have low : ∑ j ∈ Finset.range e, FiniteMassSubmoduleSystem.rank (M := M) ((D.saturatedHull e).fiber p ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - j)) =
      FiniteMassSubmoduleSystem.rank (D.sections e) := by
    rw [D.rangeIdentity_12 hp]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inf_eq_right.2 ((D.stepEqAdd_2 p j).trans_le (SaturatedFamily.iSupMonoSubmoduleSystemLe (AntiSumRangeSuccTheory.isSaturatedBound_2 D (Finset.mem_range.1 hj)) p))]
  have high : ∀ j : ℕ, (D.saturatedHull e).fiber p ⊓ (D.saturatedFiltration.fiber p).step (D.sumR - (e + j : ℕ)) = (D.saturatedHull e).fiber p := fun j =>
    inf_eq_left.2 ((SaturatedFamily.iSupMonoSubmoduleSystemLe (AntiSumRangeSuccTheory.isSaturatedBound_2 D (by omega)) p).trans_eq (D.stepEqAdd_2 p _).symm)
  simp only [Finset.sum_range_add, low, high, SaturatedFamily.tendstoNhdsUniqueEq _ hp, isSaturatedEqMatrixZMod, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at cardBound_2
  push_cast at cardBound_2
  linarith
theorem antisymmGeOfTendstoEq (e : ℕ) {p : K × K} (hp : p ≠ 0) :
    D.matrixInProof_240 (D.saturatedHull e) = conePairing (L2Filtration.ofLatticeElement ((D.saturatedHull e).fiber p)) (D.saturatedFiltration.fiber p) := by
  refine (D.leOfTendstoTendstoGtLe (D.isSaturated_2 e) hp).antisymm
    (ge_of_tendsto (D.tendstoGt_34 (D.isSaturated_2 e)) ((eventually_ge_atTop e).mono fun e' he => ?_))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have le : FiniteMassSubmoduleSystem.rank (D.generatedSections e (e + j)) ≤ FiniteMassSubmoduleSystem.rank (M := M) ((D.saturatedHull e).b (e + j) ⊓ D.sections (e + j)) :=
    FiniteMassSubmoduleSystem.strictMono_rank.monotone (le_inf (D.ltOrGeLeTopLe he) (D.famLe he))
  rw [addEqMatrixZMod] at le
  rw [D.matrixZModIdentity_29 e hp, isSaturatedEqMatrixZMod]
  push_cast
  linarith
theorem addBound_203 {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    D.matrixInProof_240 𝔟 + D.matrixInProof_240 limInProof_3 ≤ D.matrixInProof_240 (𝔟.algebraicIndependentAlgebraic limInProof_3) + D.matrixInProof_240 (𝔟.degreeOfLeN limInProof_3) := by
  refine le_of_tendsto_of_tendsto' ((D.tendstoGt_34 h).add (D.tendstoGt_34 h'))
    ((D.tendstoGt_34 (h.algebraicIndependentAlgebraic h')).add (D.tendstoGt_34 (h.degreeOfLeN h'))) fun e => ?_
  have cNePow := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf (M := M) (𝔟.b e ⊓ D.sections e) (limInProof_3.b e ⊓ D.sections e)
  have join : FiniteMassSubmoduleSystem.rank (M := M) (𝔟.b e ⊓ D.sections e ⊔ limInProof_3.b e ⊓ D.sections e) ≤
      FiniteMassSubmoduleSystem.rank (M := M) ((𝔟.algebraicIndependentAlgebraic limInProof_3).b e ⊓ D.sections e) := FiniteMassSubmoduleSystem.strictMono_rank.monotone
    (sup_le (inf_le_inf_right _ (SaturatedFamily.leSupLeftLeSupRightLe e)) (inf_le_inf_right _ (SaturatedFamily.leSupRightLe_2 e)))
  have meet : 𝔟.b e ⊓ D.sections e ⊓ (limInProof_3.b e ⊓ D.sections e) = (𝔟.degreeOfLeN limInProof_3).b e ⊓ D.sections e := (inf_inf_distrib_right ..).symm
  rw [meet] at cNePow
  linear_combination join - cNePow + (e - D.sumR) * SaturatedFamily.addIdentity_132 h h'
theorem finLeOfTendstoOfTendstoLe {N : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M N) (D' : Data N k) (hg : D'.g = D.g) (hR : D'.R = D.R)
    (hz : ∀ v, D'.z v = d.mapFiltration (D.z v)) {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) : D.matrixInProof_240 𝔟 ≤ D'.matrixInProof_240 (𝔟.valueNonnegPolynomialLe d) := by
  obtain ⟨fin, rk, -⟩ := 𝔟.tendstoIdentity_2 d h
  refine le_of_tendsto_of_tendsto' (D.tendstoGt_34 h) (D'.tendstoGt_34 fin) fun e => ?_
  rw [rk, sumR, sumR, hR, ← d.rank_app]
  refine sub_le_sub_right (FiniteMassSubmoduleSystem.strictMono_rank.monotone (((d.app _).mono.map_inf_le _ _).trans ?_)) _
  exact inf_le_inf (ValCastSuccValSuccTheory.famBound_2 (fun e => d.app (Fin e) (𝔟.b e)) e) (leIInfSubLe d D D' hg hR hz e)
omit [Infinite K] in
private theorem integrableEqStep_4 (c : SaturatedFiltration M) :
    Integrable (fun a => D.matrixInProof_240 (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) ∧
      D.TotalDegreeTopCondition c = ∫ a, (D.matrixInProof_240 (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) := by
  have con := fun v => AntiSumRangeSuccTheory.integrableGtStep_4 c (·.matrixLimUnder (D.g v) (D.z v) (D.R v))
    (by rw [AntiSumRangeSuccTheory.constEqMatrix (D.det v) (D.int v), L2Filtration.botEqZero, matrixEqZero_2])
    ((AntiSumRangeSuccTheory.constEqMatrix (D.det v) (D.int v) ⊤).trans (L2Filtration.topIdentity_3 _))
  have dg := AntiSumRangeSuccTheory.integrableGtStep_4 c SaturatedFamily.degree (SaturatedFamily.constEqZero _).2 (SaturatedFamily.constEqZero _).2
  simp only [ite_self, sub_zero] at dg
  have split : (fun a => D.matrixInProof_240 (c.step a) - if a < 0 then ∑ v, (D.z v).firstMoment else 0) = fun a =>
      ∑ v, ((c.step a).matrixLimUnder (D.g v) (D.z v) (D.R v) - if a < 0 then (D.z v).firstMoment else 0) - (c.step a).degree := by
    funext a
    rw [matrixInProof_240, Finset.sum_sub_distrib]
    split_ifs
    · ring
    · simp
  have sum := integrable_finsetSum Finset.univ fun v _ => con v
  rw [split, integral_sub sum dg, integral_finsetSum _ fun v _ => con v]
  exact ⟨sum.sub dg, rfl⟩
private theorem intEqLe (c : SaturatedFiltration M) {p : K × K} (hp : p ≠ 0) : D.TotalDegreeTopCondition c ≤ conePairing (c.fiber p) (D.saturatedFiltration.fiber p) := by
  obtain ⟨int, eq⟩ := D.integrableEqStep_4 c
  obtain ⟨isIntegralIff, eq'⟩ := AntiSumRangeSuccTheory.integrableEqStep (c.fiber p) (D.saturatedFiltration.fiber p)
  rw [D.sumIdentity_3 hp] at isIntegralIff eq'
  rw [eq, eq']
  exact integral_mono int isIntegralIff fun a => sub_le_sub_right (D.leOfTendstoTendstoGtLe (c.deg a) hp) _
theorem finrankPos (c : SaturatedFiltration M) : D.TotalDegreeTopCondition c ≤ c.limUnderCofinite D.saturatedFiltration :=
  ge_of_tendsto' (c.tendstoGtMatrix_7 D.saturatedFiltration) fun s => D.intEqLe c (valueNeZero_4 s)
theorem onePointInftyEq : D.TotalDegreeTopCondition D.saturatedFiltration = D.saturatedFiltration.limUnderCofinite D.saturatedFiltration := by
  have hp := valueNeZero_4 (K := K) OnePoint.infty
  rw [D.saturatedFiltration.powIdentity_8 hp, ← matrixEqPow, (AntiSumRangeSuccTheory.integrableEqStep _ _).2, D.sumIdentity_3 hp, (D.integrableEqStep_4 _).2]
  exact integral_congr_ae (.of_forall fun a => congrArg (· - _) (D.antisymmGeOfTendstoEq _ hp))
end Data
theorem distBound_197 (D D' : Data M k) (hg : D.g = D'.g) : D.saturatedFiltration.matrixStep D'.saturatedFiltration ≤ ∑ v, dist (D.z v) (D'.z v) := by
  have deg : ∀ (E : Data M k) (c : SaturatedFiltration M), E.TotalDegreeTopCondition c = ∑ v, c.isIntegralToSubring (E.g v) (E.z v) - c.ringHomEqSupport := fun E c => by
    simp only [Data.TotalDegreeTopCondition, fun v => SaturatedFiltration.natAbsInlBoundEq (E.det v) c (E.int v)]
  have h₁ := D.finrankPos D'.saturatedFiltration
  have h₂ := D'.finrankPos D.saturatedFiltration
  have h₃ := D.onePointInftyEq
  have h₄ := D'.onePointInftyEq
  have distBound_4 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    SaturatedFiltration.subLeDist_7 (D.det v) D.saturatedFiltration D'.saturatedFiltration (D.z v) (D'.z v)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at distBound_4
  rw [AntiSumRangeSuccTheory.matrixIdentityEq_5] at h₁
  simp only [deg, ← hg] at h₁ h₂ h₃ h₄
  exact AntiSumRangeSuccTheory.sqrtBound_8 (Finset.sum_nonneg fun _ _ => dist_nonneg) (le_trans (by linarith) distBound_4)
theorem distBound_11 (D D' : Data M k) (hg : D.g = D'.g) (p : K × K) (hp : p ≠ 0) :
    dist (D.saturatedFiltration.fiber p) (D'.saturatedFiltration.fiber p) ≤ ∑ v, dist (D.z v) (D'.z v) := by
  refine (Real.le_sqrt_of_sq_le ?_).trans (distBound_197 D D' hg)
  rw [integrableOnEqIoi, D.saturatedFiltration.powIdentity_8 hp, D'.saturatedFiltration.powIdentity_8 hp]
  linarith [D.saturatedFiltration.matrixBound_73 D'.saturatedFiltration hp]
theorem aIdentity (D : Data M k) (p : K × K) (hp : p ≠ 0) (y : M.F) :
    ∑ v, conePairing (D.z v) y ≤ conePairing (D.saturatedFiltration.fiber p) y := by
  have step : ∀ S, ∑ v, conePairing (L2Filtration.ofLatticeElement S) (D.z v) ≤ conePairing (L2Filtration.ofLatticeElement S) (D.saturatedFiltration.fiber p) := fun S => by
    simpa only [Data.matrixInProof_240, fun v => AntiSumRangeSuccTheory.constEqMatrix (D.det v) (D.int v), (SaturatedFamily.constEqZero S).2, sub_zero,
      SaturatedFamily.constEqS] using D.leOfTendstoTendstoGtLe (SaturatedFamily.constEqZero S).1 hp
  simp only [matrixIdentity _ y, L2Filtration.integrableEqStep y]
  rw [← integral_finsetSum _ fun v _ => y.integrableGtStep_2 _]
  refine integral_mono (integrable_finsetSum _ fun v _ => y.integrableGtStep_2 _) (y.integrableGtStep_2 _) fun a => ?_
  simp only [Finset.sum_sub_distrib, D.sumIdentity_3 hp, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact sub_le_sub_right (step _) _
theorem sumIdentitySumUnivTwoEq (D : Data M 2) (p : K × K) (hp : p ≠ 0) : D.saturatedFiltration.fiber p = D.z 0 ⊞₂ D.z 1 := by
  refine (L2Filtration.zIdentity_6 (fun a b => ?_) (by rw [D.sumIdentity_3 hp, Fin.sum_univ_two])).symm
  have := AntiSumRangeSuccTheory.stepBoundInProof_30 D ![a, b] p
  rw [Fin.sum_univ_two] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)).trans this
theorem sumIdentitySumUnivOneEq (D : Data M 1) (p : K × K) (hp : p ≠ 0) : D.saturatedFiltration.fiber p = D.z 0 := by
  refine (L2Filtration.xEqY_5 (fun a => ?_) (by rw [D.sumIdentity_3 hp, Fin.sum_univ_one])).symm
  have := AntiSumRangeSuccTheory.stepBoundInProof_30 D ![a] p
  rw [Fin.sum_univ_one] at this
  exact (le_iInf (α := M.Sub Unit) (Fin.forall_fin_one.2 le_rfl)).trans this
theorem valueEqZero_127 (D : Data M 0) (p : K × K) (hp : p ≠ 0) : D.saturatedFiltration.fiber p = 0 := by
  have int : IsIntegerStepWithin (D.saturatedFiltration.fiber p) 0 := D.onePointInfty hp
  refine (L2Filtration.xEqY_5 (fun a => ?_) (by simp [D.sumIdentity_3 hp, L2Filtration.valueEqZero_6])).symm
  rw [L2Filtration.stepEqBot]
  split_ifs with ha
  · exact int.2.1.ge.trans ((D.saturatedFiltration.fiber p).anti (by simpa using ha))
  · exact bot_le

end BinaryForms
end ArithmeticProofFramework
