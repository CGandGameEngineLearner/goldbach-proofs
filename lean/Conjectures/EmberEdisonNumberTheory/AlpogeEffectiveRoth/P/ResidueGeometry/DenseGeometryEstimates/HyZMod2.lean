import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_37

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem submoduleMatrix_89 {y : PrimePowerFiltrationRule W (j + 1)} {y' : PrimePowerFiltrationRule W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E E₂)) (v : Fin 3) :
    IsFixedByStabilizer (pairVariables E E₂) (y (isHomogeneousMemAlgebraMap E E₂ ((toNNRealSubmodule v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  submoduleMatrixGt ((hy.aevalEqU (indepIff.1 (shiftZMod hE _)).1).mono (shiftZMod_2 (ExportDependsOnTheory.submoduleInjective _ _) (ExportDependsOnTheory.submoduleInjective_2 _ _) _))
    (((hy'.comp (polynomialIdentityZMod (Nat.le_succ j))).aevalEqU (indepIff.1 hE).2.1).mono
      (ExportDependsOnTheory.submoduleInjective_2 _ _))

theorem eqvIdentity_3 (hp : 7 ≤ p) (θ : ℝ≥0) {y : PrimePowerFiltrationRule W (j + 1)} {y' : PrimePowerFiltrationRule W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : MixedSampleSpace → ZMod (p ^ (j + 1))} (hE : IsUniformLocal (pairVariables E E₂)) (g : mixedRenamingGroup) :
    g • eqvInProof_7 θ y y' E E₂ = eqvInProof_7 θ y y' (moveVar g E) (moveVar g E₂) := by
  unfold eqvInProof_7
  rw [submoduleLocGt hp hE.1 (submoduleMatrix_89 hy hy' hE) θ g]
  congr 1
  funext v
  rw [isometrySmulLipschitzWithEq, hy g _ (indepIff.1 (shiftZMod hE _)).1, locIdentity_7,
    (hy'.comp (polynomialIdentityZMod (Nat.le_succ j))) g _ (indepIff.1 hE).2.1]

end PrimeNeZeroCondition_37

open PrimeNeZeroCondition_37 in
theorem hyZMod : PrimeNeZeroCondition_37 := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := isRatLeSqrt (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : MixedSampleSpace => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : MixedSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : MixedSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : IsUniformLocal (pairVariables A₁ A₂) := hA
  have u₁ := (indepIff.1 hA).1
  obtain ⟨eqv, -⟩ := eqvEqY u₁ (submoduleMatrix_11 A₁ (eqvInProof_7 θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : moveVar g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : moveVar g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, locIdentity_6 (submoduleMatrix_11 _ _), locIdentity_3, eqvIdentity_3 hp θ hy hy' hA, g₂]

end Arithmetic.E.DenseGeometryEstimates
