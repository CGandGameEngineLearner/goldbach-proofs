module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.LamBox
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.ExpectLeExpectMulExpect

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
open RadialMetricAction ExpectSumCommExpectConstTheory

section Field
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k m : ℕ}

def matrixInProof_354 (i : Fin (m + 1)) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -((i : ℕ) + 1); 0, 1]

theorem supportMonomialEqMatrix_4 (i : Fin (m + 1)) : BinaryForms.toZeroMatrix (boxSubmoduleZMod_2 K i : OnePoint K) = intMatrixCast K (matrixInProof_354 i) := by
  rw [onePointIdentity_5]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matrixInProof_354, boxSubmoduleZMod_2]

theorem univSupLeAdd (i : Fin (m + 1)) : maxEntryNatAbs (matrixInProof_354 i) ≤ m + 1 := by
  refine Finset.sup_le fun ⟨a, b⟩ _ => ?_
  have := i.2
  fin_cases a <;> fin_cases b <;> simp [matrixInProof_354]
  omega

theorem dataInProof_6 {c : Fin k → K} (h : Function.Injective c) (U : Fin k → M.Sub Unit) {x : K}
    (hx : ∀ v, x ≠ c v) : (dataInProof_2 c h U).subalgebraMvPolynomial (x, 1) :=
  ⟨valueNeZero_4 x, fun v => by simpa [BinaryForms.Data.natDegreeNeEval, dataInProof_2, onePointIdentity_5, ← sub_eq_add_neg, sub_eq_zero] using hx v⟩

theorem injectiveDataEqData [Infinite K] (hM : M.mass = 1) {ι : Type} {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {z : ι → M.F}
    {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) {x : K} (hx : ∀ v, x ≠ ν (σ v)) :
    injectiveData hM ν ϑ r z σ x = (ϑ • (dataInProof_2 _ h (lab ϑ r z σ)).ringHomBound (x, 1)).shift (-(r * ϑ)) := by
  rw [injectiveDataEqLab hM h, ← BinaryForms.Data.stepIdentityUnusedVariablesEq _ (dataInProof_6 h _ hx)]

theorem stepIdentity_22 {W : GaussianGeometry K} (g : mixedRenamingGroup) (z : W.M.F) (a : ℝ) :
    L2Filtration.ofLatticeElement ((g • z).step a) = g • (L2Filtration.ofLatticeElement (z.step a) : W.M.F) :=
  (L2Filtration.stepIdentityApplyIteEq _ (W.rank_act g Unit) ((W.act.hom g).app Unit).map_top' _).symm
end Field

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {k m : ℕ}

theorem dataIdentity {σ : Fin k → Fin (m + 1)} (h : Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ)) {U : Fin k → A.M.Sub Unit}
    (hU : ∀ v, A.IsFiniteStepGenerated (L2Filtration.ofLatticeElement (U v))) :
    ∃ E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A k, E.toData = dataInProof_2 _ h U ∧ E.H = m + 1 ∧ ∀ v, E.existsIsUnitFactorial v = matrixInProof_354 (σ v) :=
  ⟨{ toData := dataInProof_2 _ h U
     existsIsUnitFactorial := fun v => matrixInProof_354 (σ v)
     cast := fun v => supportMonomialEqMatrix_4 (σ v)
     one := fun v => by simp [matrixInProof_354]
     fin := hU
     H := m + 1
     bound := fun v => univSupLeAdd (σ v) }, rfl, rfl, fun _ => rfl⟩

variable {ϑ : ℝ≥0} {r : ℕ} {z₀ : A.M.F} (g : Fin (m + 1) → mixedRenamingGroup) {σ : Fin (2 * r) → Fin (m + 1)}

theorem labIdentity_3 (hA : NumberFieldAlgebraMapCondition d C) (hValuePos_4 : 0 < ϑ) (fin : A.IsFiniteStepGenerated z₀) (cellInProof : StepStepConditionCondition z₀ ϑ (r * ϑ)) :
    (∀ v, A.IsFiniteStepGenerated (L2Filtration.ofLatticeElement (lab ϑ r (fun i => g i • z₀) σ v))) ∧
      ϑ * ∑ v, d.D (L2Filtration.ofLatticeElement (lab ϑ r (fun i => g i • z₀) σ v)) = d.D z₀ := by
  obtain ⟨h₁, h₂⟩ := stepIdentity_32 hA fin (show (0 : ℝ) < ϑ from hValuePos_4) cellInProof
  simp only [lab, subInProof_72, stepIdentity_22]
  exact ⟨fun v => (h₁ _).valuationStrictBound _, by rw [← h₂]; congr 1; exact Finset.sum_congr rfl fun v _ => d.actNatAbsEq _ (h₁ _)⟩

theorem injectiveDataLeLog (hA : NumberFieldAlgebraMapCondition d C) (hValuePos_4 : 0 < ϑ) (fin : A.IsFiniteStepGenerated z₀) (cellInProof : StepStepConditionCondition z₀ ϑ (r * ϑ))
    (h : Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ)) :
    A.IsFiniteStepGenerated (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) ϑ r (fun i => g i • z₀) σ 0) ∧
      d.D (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) ϑ r (fun i => g i • z₀) σ 0) ≤
        d.D z₀ + ϑ * (C * (2 * r) ^ 2 * Real.log (2 * (m + 1) * (2 * r))) := by
  obtain ⟨h₁, h₂⟩ := labIdentity_3 g (σ := σ) hA hValuePos_4 fin cellInProof
  obtain ⟨E, hE, hH, -⟩ := dataIdentity h h₁
  have off : ∀ v, (0 : ℚ) ≠ boxSubmoduleZMod_2 ℚ (σ v) := fun v => (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)).symm
  have point : atTopElim (0, 1) = (0, 1) := by simp [atTopElim]
  have dEqAdd : E.sumR = 2 * r := by simp [hE, BinaryForms.Data.sumR, dataInProof_2]
  have pairIdentity := hA.clsInProof E (0, 1) isCoprime_one_right (by rw [point, hE]; exact dataInProof_6 h _ off)
  rw [injectiveDataEqData A.mass h off, d.natAbsEqMul_2]
  refine ⟨((ArithmeticGaussianGeometry.imageSubset _ h₁ _).smul _).natAbsInProof _, ?_⟩
  rw [point, dEqAdd, hH, hE] at pairIdentity
  rw [← h₂, ← mul_add]
  refine mul_le_mul_of_nonneg_left (pairIdentity.trans_eq ?_) ϑ.2
  simp [ht, dataInProof_2]

theorem distLeMul_18 (P : Nat.Primes) (h : Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ))
    (h' : Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod P) ∘ σ)) {E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A (2 * r)}
    (hE : E.toData = dataInProof_2 _ h (lab ϑ r (fun i => g i • z₀) σ)) (hg : ∀ v, E.existsIsUnitFactorial v = matrixInProof_354 (σ v)) {δ : ℝ}
    (hδ : ∀ E' : BinaryForms.Data (A.res P).M (2 * r), E.ResCondition P E' → ∀ x : ℤ × ℤ, E'.subalgebraMvPolynomial (x.1, x.2) →
      dist (A.reduceFiltration P (E.ringHomBound (atTopElim x))) (E'.ringHomBound (x.1, x.2)) ≤ δ) (x : ℕ) (hx : ∀ v, (x : AlgebraicClosureZMod P) ≠ boxSubmoduleZMod_2 _ (σ v)) :
    dist (A.reduceFiltration P (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) ϑ r (fun i => g i • z₀) σ x))
      (injectiveData (A.res P).mass (boxSubmoduleZMod_2 _) ϑ r (fun i => g i • A.reduceFiltration P z₀) σ x) ≤ ϑ * δ := by
  have off : ∀ v, (x : ℚ) ≠ boxSubmoduleZMod_2 ℚ (σ v) := fun v e => hx v (congrArg _ (Nat.cast_injective e))
  have red : E.ResCondition P (dataInProof_2 _ h' (lab ϑ r (fun i => g i • A.reduceFiltration P z₀) σ)) := by
    refine ⟨fun v => (hg v).symm ▸ supportMonomialEqMatrix_4 (σ v), fun v => ?_, by rw [hE]; rfl⟩
    rw [hE]
    simp only [dataInProof_2, lab, subInProof_72, ArithmeticGaussianGeometry.resEqRed_2, ← resIdentity_7, ArithmeticGaussianGeometry.resEqRed]
  have key := hδ _ red (x, 1) (by simpa using dataInProof_6 h' _ hx)
  rw [injectiveDataEqData _ h off, injectiveDataEqData _ h' hx, ArithmeticGaussianGeometry.resIdentity_9, ArithmeticGaussianGeometry.resIdentity, L2Filtration.distIdentity_17,
    RadialMetricAction.distIdentity]
  refine mul_le_mul_of_nonneg_left ?_ ϑ.2
  simpa [atTopElim, hE] using key

end ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
