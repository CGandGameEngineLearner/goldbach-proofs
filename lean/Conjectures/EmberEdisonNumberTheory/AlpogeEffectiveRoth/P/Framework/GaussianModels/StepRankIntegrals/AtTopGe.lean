module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.CardBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.OfApply

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hvImpl : GaussianRealCondition v)
include hm hvImpl
theorem cardBound_27 (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => z ⊞₂ y i) β ≤ jd v y β + Fintype.card ρ * z.firstMoment := by
  rw [stepIdentityEq_2 hm hvImpl, stepIdentityEq_2 hm hvImpl, ← VolumeRealIooOfLeIInfTheory.cardIdentity_29, add_comm, ← L2Filtration.addIdentity]
  exact L2Filtration.measureIdentityIntegralMonoAeLe (VolumeRealIooOfLeIInfTheory.stepBoundInProof_21 hvImpl z y β)
theorem integralMonoIntegrableLe {M' : FiniteMassSubmoduleSystem.{u} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => d.mapFiltration (y i)) β ≤ jd v y β :=
  integral_mono (integrableInProof_2 (d.eNNRealLeMetric.trans hm) hvImpl _ β) (integrableInProof_2 hm hvImpl y β)
    fun _ => sub_le_sub_right (VolumeRealIooOfLeIInfTheory.transEqLe_2 d _) _
theorem antitoneGe {z : M.F} (hz : z.firstMoment = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => jd v (fun i => ϱ • z ⊞₂ y i) β := by
  intro ϱ realInProof_38 h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split : ∀ i, (ϱ + η) • z ⊞₂ y i = η • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [boxMidIdentityEq, ← L2Filtration.addIdentity_144, boxMidIdentityEq, boxMidIdentityEq (y i)]
  simp only [split]
  simpa [L2Filtration.mulIdentity_2, hz] using cardBound_27 hm hvImpl (η • z) (fun i => ϱ • z ⊞₂ y i) β
private theorem stepConditionBound_3 {z : M.F} (hz : z.firstMoment = 0) (C : M.SubAntiAntitoneCastSuccLeSuccData)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    jd v (fun i => C.stepCondition_4 (ϱ • z ⊞₂ y i)) β ≤ jd v (fun i => C.stepCondition_4 (y i)) β := by
  have comapBoundZeroLeOneLe : ∀ x, conePairing (C.valueNonnegPolynomialLe.mapFiltration z) (C.valueNonnegPolynomialLe.mapFiltration x) = conePairing z x := fun x => C.distIdentity_6 hC (by
    rw [conePairing, distIdentity_4, powEqMatrix, matrixEqPow]
    ring)
  have box : ∀ i, C.stepCondition_4 (ϱ • z ⊞₂ y i) = C.valueNonnegPolynomialLe.mapFiltration (ϱ • z) ⊞₂ C.stepCondition_4 (y i) := fun i =>
    C.valueNonnegPolynomialLe.continuousContinuousEq (by rw [C.valueNonnegPolynomialLe.continuousContinuousEq_2, matrixIdentity_4, matrixIdentity_4, comapBoundZeroLeOneLe])
  simp only [box]
  simpa [C.valueNonnegPolynomialLe.matrixEq_3, L2Filtration.mulIdentity_2, hz] using
    cardBound_27 (C.valueNonnegPolynomialLe.eNNRealLeMetric.trans hm) hvImpl (C.valueNonnegPolynomialLe.mapFiltration (ϱ • z)) (fun i => C.stepCondition_4 (y i)) β
private theorem stepConditionBound_2 {z : M.F} (hz : z.firstMoment = 0) (sumLeMul : ∀ a, z.rankMeasure {a} = 0) (C : M.SubAntiAntitoneCastSuccLeSuccData)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y : κ → M.F} {ξ : ℝ≥0} (hy : ∀ i, (y i).LowStepFtopData ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ϱ : ℝ≥0 in atTop, jd v (fun i => ϱ • z ⊞₂ y i) 0 ≤ jd v (fun i => C.stepCondition_4 (y i)) 0 + ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(VolumeRealIooOfLeIInfTheory.tendstoGeCard (κ := κ) (g := g) (ξ := ξ) C sumLeMul).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small hLamBound_3
  linarith [VolumeRealIooOfLeIInfTheory.stepConditionLeCard C hg hy hLamBound_3 hm hvImpl ξ.2, stepConditionBound_3 hm hvImpl hz C hC y 0 ϱ]
theorem atTopGe {z : M.F} (hz : z.firstMoment = 0) (sumLeMul : ∀ a, z.rankMeasure {a} = 0) (C : M.SubAntiAntitoneCastSuccLeSuccData)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      jd v (fun i => ϱ • z ⊞₂ y i) β ≤ jd v (fun i => C.stepCondition_4 (y i)) β + ε := by
  intro ε hε
  let x : κ → M.F := fun i => (y i).shift (β i)
  have clip : Tendsto (fun n : ℕ => ∑ i, dist (x i) ((x i).truncate n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => L2Filtration.tendstoGtDist_2 (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hm' : C.grImpl.mass = 1 := C.valueNonnegPolynomialLe.eNNRealLeMetric.trans hm
  have hStepConditionBound : jd v (fun i => C.stepCondition_4 ((x i).truncate n)) 0 - jd v (fun i => C.stepCondition_4 (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).truncate n) := by
    refine (le_abs_self _).trans ((subLeDist_8 hm' hvImpl _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [FiniteMassSubmoduleSystem.SubAntiAntitoneCastSuccLeSuccData.appGt, dist_comm] using C.valueNonnegPolynomialLe.lipschitzWithInProof_2.dist_le_mul (x i) ((x i).truncate n)
  filter_upwards [stepConditionBound_2 hm hvImpl hz sumLeMul C hC (fun i => L2Filtration.lowIteEqLeft (x i) n)
    (show 0 < ε / 3 by positivity)] with ϱ bounded
  have isOpenMemTarget : jd v (fun i => ϱ • z ⊞₂ x i) 0 - jd v (fun i => ϱ • z ⊞₂ (x i).truncate n) 0 ≤
      ∑ i, dist (x i) ((x i).truncate n) := by
    refine (le_abs_self _).trans ((subLeDist_8 hm hvImpl _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using distBound (ϱ • z) (x i) (ϱ • z) ((x i).truncate n)
  have raise : jd v (fun i => ϱ • z ⊞₂ y i) β = jd v (fun i => ϱ • z ⊞₂ x i) 0 := by
    simp only [natAbsIdentity_12 hm hvImpl _ β, x, boxMidIdentityEq (ϱ • z), L2Filtration.natAbsIdentity_2]
  have hStepConditionIdentity_3 : jd v (fun i => C.stepCondition_4 (y i)) β = jd v (fun i => C.stepCondition_4 (x i)) 0 := natAbsIdentity_12 hm' hvImpl _ β
  linarith
end

end ArithmeticProofFramework
