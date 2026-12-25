module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.LamBound
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.TowerStepDistances.SubmoduleBound3
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.Iterate
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.MaximalIdealIdentity2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ} (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem existsStarIdentityAevalIdentity {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCondition_3 d n C₀ j a c → KeepKeepData d n C₀ j a' C' :=
  MvPolynomialReflMoveIntegerCases.starIdentity hA h₀ hj a'
theorem existsAevalIdentity {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, KeepKeepData d n C₀ j a c → SubIffFamCondition_2 d n C₀ j a' C' :=
  MvPolynomialReflMoveIntegerCases.aevalIdentity_8 hA h₀ hj a'
theorem existsUnusedSectionVars {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCondition_2 d n C₀ j a c → SubIffFamCondition_3 d n C₀ j a c → SubIffFamCondition d n C₀ j a' C' :=
  MvPolynomialReflMoveIntegerCases.castAddEqV hA h₀ hj a'
theorem existsUnusedSectionVars_2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SubIffFamCondition d n C₀ j a c → SubIffFamCondition_3 d n C₀ (j + 1) a' C' :=
  MvPolynomialReflMoveIntegerCases.maximalIdealIdentity_2 hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem unusedSectionVarsInProof (a : ℕ) : SubIffFamCondition_3 d n C₀ 0 a 0 :=
  MvPolynomialReflMoveIntegerCases.filterUpwardsIsRat hA a

end ArithmeticProofFramework.ResidueGeometry
