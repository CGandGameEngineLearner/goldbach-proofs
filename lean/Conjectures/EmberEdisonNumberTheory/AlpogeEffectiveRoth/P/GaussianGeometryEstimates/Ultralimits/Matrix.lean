module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.DistLePow
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

theorem oneSmulEq_2 {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (hM : M.mass = 1) {k : ℕ} (D : BinaryForms.Data M k)
    {N : Fin k → OnePoint K} (hg : ∀ v, D.g v = BinaryForms.toZeroMatrix (N v)) {s : K × K} (hs : s ≠ 0) :
    supportMonomialData_3 hM N D.z s = (D.h hM).fiber s :=
  supportMonomialDataEq hM D N (fun v => ⟨1, by rw [hg, one_smul]⟩) hs

def matrixInProof_228 : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![1, 0; 0, 1], !![1, -1; 0, 1], !![0, 1; -1, 0]]
theorem matrixIdentity_237 (K : Type) [Field K] (v : Fin 3) : BinaryForms.toZeroMatrix (onePoint_2 K v) = intMatrixCast K (matrixInProof_228 v) := by
  ext i j
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [onePoint_2, BinaryForms.toZeroMatrix, matrixInProof_228, intMatrixCast]
theorem matrixEqOne_34 (v : Fin 3) : (matrixInProof_228 v).det = 1 := by
  fin_cases v <;> simp [matrixInProof_228]
theorem matrixLeOne (v : Fin 3) : maxEntryNatAbs (matrixInProof_228 v) ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  obtain ⟨i, j⟩ := p
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [matrixInProof_228]
theorem valueNeZero_108 (K : Type) [Field K] : ((0, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

variable {A : ArithmeticGaussianGeometry} {Γ : Type} {Z : MixedSampleSpace → Γ} {I : Finset MixedAlphabetIndex} {l : ℝ≥0} {ρ : ℕ}
theorem labIdentity_8 (P : Nat.Primes) (h : Loc Z) : A.reduceFiltration P (lab A.toGaussianGeometry l Z) = lab (A.res P) l Z := by
  rw [lab, ArithmeticGaussianGeometry.resIdentity, ArithmeticGaussianGeometry.resIdentity_18 P (ResidueGeometry.setoidKer h), lab]
theorem resEqMatrix_2 (P : Nat.Primes) (y : A.M.F) : A.reduceFiltration P (matrixInProof_12 ρ y) = matrixInProof_12 ρ (A.reduceFiltration P y) := by
  rw [matrixInProof_12, matrixInProof_12, ArithmeticGaussianGeometry.resIdentity_10, ArithmeticGaussianGeometry.resIdentity_24]

theorem labBound {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) (hl : l ≠ 0) (h : DependsOn Z (I : Set MixedAlphabetIndex)) :
    A.IsFiniteStepGenerated (matrixInProof_12 ρ (lab A.toGaussianGeometry l Z)) ∧
    d.D (matrixInProof_12 ρ (lab A.toGaussianGeometry l Z)) ≤ C * (RadialMetricAction.radius (lab A.toGaussianGeometry l Z) + 1) ∧
    ∀ a, SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration A.F I) Unit ((matrixInProof_12 ρ (lab A.toGaussianGeometry l Z)).step a) := by
  have on := PartitionPath.zeroLeOneMove (ResidueGeometry.dependsOnIffElimInr.1 h)
  have hcovInProof := on.evalIff (ξ := l) (by positivity)
  rw [lab, ← A.scale l _ hl ⟨I, on⟩]
  obtain ⟨h₁, h₂⟩ := hA.filterLocal _ 1 0 one_pos ρ ⟨I, hcovInProof⟩
  refine ⟨h₁, h₂, fun a => ?_⟩
  rw [matrixInProof_12, L2Filtration.stepIdentity]
  split_ifs
  exacts [SubmoduleSystem.GeneratedBy.top _, .gen ⟨_, _, ⟨I, hcovInProof⟩, hcovInProof, rfl⟩, .bot _]

theorem lab_5 {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) (h : Loc Z) : A.IsFiniteStepGenerated (matrixInProof_12 ρ (lab A.toGaussianGeometry l Z)) := by
  rcases eq_or_ne l 0 with rfl | hl
  · rw [lab, RadialMetricAction.valueEqZero_3]
    exact (ArithmeticGaussianGeometry.IsFiniteStepGenerated.aevalIff.inlBound 0 one_pos).inlConditionLeDist ρ
  · exact (labBound hA hl h.choose_spec).1

theorem massBound {d : ArakelovDegree A} {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) {y : Fin 3 → A.M.F} (hf : ∀ v, A.IsFiniteStepGenerated (y v))
    (hρ : ∀ v, BinaryForms.IsIntegerStepWithin (y v) ρ) (P : Nat.Primes) : RadialMetricAction.radius (supportMonomialData_3 A.mass (onePoint_2 ℚ) y (0, 1)) ≤
      RadialMetricAction.radius (evalIdentity_7 (K := AlgebraicClosure (ZMod P)) P (onePoint_2 _) (fun v => A.reduceFiltration P (y v))
        (0 : AlgebraicClosure (ZMod P))) := by
  obtain ⟨D, hg, rfl, hR⟩ := equivFinIdentity (M := A.M) injectiveOnePoint (ρ := fun _ => ρ) hρ
  obtain ⟨D', hg', hz', hR'⟩ := equivFinIdentity (M := (A.res P).M) injectiveOnePoint (ρ := fun _ => ρ)
    fun v => ArithmeticGaussianGeometry.supportMonomialRes P (hρ v)
  let E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData A 3 := ⟨D, matrixInProof_228, fun v => (hg v).trans (matrixIdentity_237 ℚ v), matrixEqOne_34, hf, 1, matrixLeOne⟩
  obtain ⟨evalInProof_2, h0, -, hP⟩ := hA.goodReduction E
  have completionIdentity := (hP P D' ⟨fun v => (hg' v).trans (matrixIdentity_237 _ v), congrFun hz', hR'.trans hR.symm⟩).1
    (0, 1) (0, 1) (valueNeZero_108 ℚ) (valueNeZero_108 _)
  rw [← oneSmulEq_2 _ D' hg' (valueNeZero_108 _), ← oneSmulEq_2 _ D hg (valueNeZero_108 ℚ), hz'] at completionIdentity
  rw [evalIdentityEqSupportMonomial (A.res P).mass P injectiveOnePoint fun v => ⟨ρ, ArithmeticGaussianGeometry.supportMonomialRes P (hρ v)⟩]
  exact le_of_sq_le_sq (completionIdentity.ge.trans' (by linarith [h0 P])) (valueNonneg _)

end ArithmeticProofFramework.Ultralimits
