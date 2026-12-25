module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.ExpMemC
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.InjectiveLePow

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
open RadialMetricAction Finset

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev lab (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  subInProof_72 ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem injectiveDataEqLab (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hM ν ϑ r z σ s = (ϑ • (expMemC hM h (lab ϑ r z σ)).fiber (s, 1)).shift (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem injectiveDataEqZero_2 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : injectiveData hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem injectiveDataEqLab_2 (h : Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = ϑ ^ 2 * (expMemC hM h (lab ϑ r z σ)).ringHomEqSupport :=
  dite_eq_left h
omit [Fintype ι] in
theorem injectiveDataEqZero (h : ¬ Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem matrixIdentity_280 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    conePairing u (injectiveData hM ν ϑ r z σ s) = -(r * ϑ) * u.firstMoment + ϑ * conePairing u ((expMemC hM h (lab ϑ r z σ)).fiber (s, 1)) := by
  rw [injectiveDataEqLab hM h, L2Filtration.matrixIdentity_26, matrixIdentity_2, add_comm]

omit [Fintype ι] in
theorem injectiveDataEqLab_3 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).firstMoment = -(r * ϑ) + ϑ * ∑ v, val (lab ϑ r z σ v) := by
  have : totalRank (M.Sub Unit) = 1 := hM
  rw [injectiveDataEqLab hM h, L2Filtration.natAbsEqAdd, L2Filtration.mulIdentity_2, sumIdentity_76, this, mul_one, add_comm]

omit [Fintype ι] in
theorem injectiveDataIdentity_3 (h : Function.Injective (ν ∘ σ)) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).firstMoment +
      ϑ * (-(r * ϑ) * ∑ v, val (lab ϑ r z σ v) + ϑ * radius ((expMemC hM h (lab ϑ r z σ)).fiber (s, 1)) ^ 2) := by
  rw [← matrixEqPow, matrixIdentity_280 hM h, matrixIdentity, matrixIdentity_280 hM h, sumIdentity_76, matrixEqPow]

omit [Fintype ι] in
theorem stepConditionInjectiveData_2 (σ : Fin (2 * r) → ι) (s : K) : StepCondition (injectiveData hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [injectiveDataEqZero_2 hM h]
    exact negNonposTransLt (by positivity)
  rw [injectiveDataEqLab hM h]
  rcases eq_or_ne ϑ 0 with rfl | hValuePos_4
  · simpa [RadialMetricAction.zero_smul'] using negNonposTransLt (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hValuePos_4, sub_self, zero_div, stepEqTop_7]
  · rw [L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hValuePos_4, stepEqBot_6]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith

omit [Fintype ι] in
theorem injectiveDataLeMul (σ : Fin (2 * r) → ι) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ≤ r * ϑ :=
  rBound_6 hM (by positivity) (stepConditionInjectiveData_2 hM σ s)

omit [Fintype ι] in
theorem injectiveDataBound (h : Function.Injective (ν ∘ σ)) (s : K) :
    radius (injectiveData hM ν ϑ r z σ s) ^ 2 + injectiveData_2 hM ν ϑ r z σ ≤ -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).firstMoment +
      ϑ * ∑ v, conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (powLeMatrix_14 hM h (lab ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [injectiveDataIdentity_3 hM h, injectiveDataEqLab_2 hM h, matrixIdentity_280 hM h, L2Filtration.matrixIdentityEq, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith

omit [Fintype ι] in
theorem distLeMul_73 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (injectiveData hM ν ϑ r z (Function.update σ v i) s) (injectiveData hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [injectiveDataEqLab hM h, injectiveDataEqLab hM h', L2Filtration.distIdentity_17, RadialMetricAction.dist_smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (distBound_145 hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [lab, Function.update_of_ne hw]

open Classical in
def supportLeLog (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem matrixLeUpdate (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    conePairing (L2Filtration.ofLatticeElement U) (injectiveData hM ν ϑ r z (Function.update σ v i) s) - conePairing (L2Filtration.ofLatticeElement U) (injectiveData hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * supportLeLog ν (Function.update σ v i) + r * ϑ * supportLeLog ν σ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((mulLeOfLeOneLeftOneBoundLe hm U _).trans (injectiveDataLeMul hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((mulLeOfLeOneLeftOneBoundLe hm U _).trans
    (injectiveDataLeMul hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [supportLeLog, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (matrixLeDist _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (oneBound_3 hm U)).trans
      (distLeMul_73 hM v i h h' s))
  · rw [injectiveDataEqZero_2 hM h', matrixEqZero]; linarith
  · rw [injectiveDataEqZero_2 hM h, matrixEqZero]; linarith
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h', matrixEqZero]; linarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem powBoundInProof_139 (hν : UnivFilterCondition ν π) : (𝔼 σ : Fin (2 * r) → ι, supportLeLog ν σ) ≤ 2 * r ^ 2 * π := by
  refine (injectiveLePow hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem matrixLePow_7 (hν : UnivFilterCondition ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z (Function.update σ v i) (ν i)) -
        conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * supportLeLog ν (Function.update σ v i) + r * ϑ * supportLeLog ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => matrixLeUpdate hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    updateIdentity_4 (supportLeLog ν) v] at step
  rw [expect_sub_distrib, ← updateIdentity_4 _ v]
  simp only [lab, Function.update_self]
  have := mul_le_mul_of_nonneg_left (powBoundInProof_139 (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith

def integralIdentityCoeffIdentity (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  radius (injectiveData hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, conePairing (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ

omit [Nonempty ι] in
theorem valueEqZero_227 (h : ¬ Function.Injective (ν ∘ σ)) : integralIdentityCoeffIdentity hM ν ϑ r z σ = 0 := by
  simp [integralIdentityCoeffIdentity, injectiveDataEqZero_2 hM h, injectiveDataEqZero hM h, matrixEqZero, valueEqZero_8]

theorem rangeLeAdd_3 (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    integralIdentityCoeffIdentity hM ν ϑ r z σ ≤ ϑ * ∑ v, (conePairing (L2Filtration.ofLatticeElement (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [valueEqZero_227 hM h, injectiveDataEqZero_2 hM h, matrixEqZero]
  have key := injectiveDataBound hM (ϑ := ϑ) (z := z) h 0
  have cellInProof : ∀ i, conePairing (z i) (injectiveData hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (injectiveData hM ν ϑ r z σ 0).firstMoment +
      ϑ * ∑ v, conePairing (L2Filtration.ofLatticeElement (subInProof_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)) := fun i => by
    rw [stepIdentity_18 hValuePos_4 (hz i), injectiveDataEqLab_3 hM h, injectiveDataEqLab_3 hM h]
    rfl
  simp only [integralIdentityCoeffIdentity, cellInProof, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith

theorem powBoundInProof_164 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterCondition ν π) (hz : ∀ i, StepStepConditionCondition (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, integralIdentityCoeffIdentity hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => rangeLeAdd_3 hM hValuePos_4 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => matrixLePow_7 hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring

end ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
