import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.DataExtIff
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubIffFamCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SumLeDist2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.LamIsRat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n C₀ : ℕ}
structure _root_.Arithmetic.ScaleRegime.IndepCondition (d : ArakelovDegree A) {s : Sc} (𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : MixedSampleSpace → ℤ
  Y : MixedSampleSpace → ℤ
  locInProof_12 : Loc X
  locInProof_4 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  isRatInProof_4 : IsRat d y₁ ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) D₁
  isRatInProof_5 : IsRat d y₂ ((Arithmetic.ScaleRegime.sumIffAeval s) + 1) D₂
  leRfl_3 : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.ValuationMvPolynomialCondition j α) X
  lift₂ : Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → mixedRenamingGroup
  E₁ : ∀ p : submoduleInProof_12 C₀ s.J, MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : submoduleInProof_12 C₀ s.J, MixedSampleSpace → ZMod ((p.1 : ℕ) ^ n)
  valuationIdentity_2 : ∀ p, IsUniformLocal (pairVariables (E₁ p) (E₂ p))
  hat : ∀ p v, FilterPrimesPrimesCondition s (isHomogeneousMemAlgebraMap (E₁ p) (E₂ p) (existsIdealMvPolynomial k v)) (moveVar (g v) X) ∧ FilterPrimesPrimesCondition s (E₂ p) (moveVar (g v) Y)
abbrev _root_.Arithmetic.ScaleRegime.IndepCondition.x {s : Sc} {𝒮 : Arithmetic.ScaleRegime.FamImpl A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : Arithmetic.ScaleRegime.IndepCondition d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : submoduleInProof_12 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := lab (𝒮 p).T j α (isHomogeneousMemAlgebraMap (U.E₁ p) (U.E₂ p) (existsIdealMvPolynomial k v)) (U.E₂ p)
variable (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀)
include hA h₀
end ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition
