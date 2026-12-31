-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements
import GaussianModel.FiniteCovers.AmbientClosure
import GaussianModel.FiniteCovers.Assembly.StageGroups
import GaussianModel.FiniteCovers.InfinitePlace.CrossingMeasureUnique
import GaussianModel.FiniteCovers.InfinitePlace.LocalGroup
import GaussianModel.FiniteCovers.InfinitePlace.LocalMap
import GaussianModel.Foundations.Motives.Conductors.CrossingMeasures
import GaussianModel.Foundations.SlidingFunctions.Assembly.CommonExtension
import GaussianModel.Foundations.SlidingFunctions.Consequences.ExplicitFormulas
import GaussianModel.Foundations.SlidingFunctions.Curves.Defs
import GaussianModel.Foundations.Zeros.AnalyticHypotheses
import GaussianModel.LanglandsGroup.Group.Chebotarev
import GaussianModel.LanglandsGroup.Group.FrobeniusClasses
import GaussianModel.LanglandsGroup.Group.LieQuotients
import GaussianModel.LanglandsGroup.Group.Morphisms
import GaussianModel.LanglandsGroup.PrimeLabels.Defs
import GaussianModel.LanglandsGroup.PrimeLabels.FrobeniusCycles
import GaussianModel.LanglandsGroup.PrimeLabels.Transfer
import GaussianModel.LanglandsGroup.PrimeLabels.Uniqueness
import GaussianModel.QuaternionForms.Cone.ExplicitFormula.LocalTerms
import GaussianModel.QuaternionForms.Cone.LocalGroups
import GaussianModel.QuaternionForms.Cone.PeriodicPlaces
import GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.Covers
import GaussianModel.QuaternionForms.LocalFactors.ExplicitFormulaFields
import GaussianModel.QuaternionForms.LocalFactors.FunctionalEquation
import GaussianModel.QuaternionForms.LocalFactors.MotiveExtensions
import GaussianModel.QuaternionForms.LocalFactors.Stabilisers
import GaussianModel.QuaternionForms.LocalFactors.ThetaCodeField
import GaussianModel.RankTwo.Automorphic.Covers.Curve.Main
import GaussianModel.RankTwo.Automorphic.HeckeCharacters.Main
import GaussianModel.LanglandsGroup.Models.Transfer
import GaussianModel.LanglandsGroup.Models.GL2
import GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import GaussianModel.LanglandsGroup.AutomorphicForms.GL2

open NumberField Filter Complex RamanujanSelberg
open GaussianFoundations GaussianFoundations.Integers QuaternionForms LanglandsGroupTheory

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

def St_one : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ X : Slices (WeilGroup p × Lie.S3), (∀ k : ℕ+, X.T k = {g | WeilGroup.deg g.1 = (k : ℕ)}) ∧ (∀ k, X.E k 1 = 1) ∧
  ∀ (χ : C(WeilGroup p × Lie.S3, ℂ)) (M : ℂ → ℂ), FactorOf (WeilGroup.Basic p) χ M → ∃ A B : Multiset ℂ, (∀ z ∈ A + B, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧
    (∀ s : ℂ, 0 < s.re → M s = eulerFactorPolynomial B ((p : ℂ) ^ (-s)) / eulerFactorPolynomial A ((p : ℂ) ^ (-s))) ∧ ∀ k : ℕ+, X.E k χ = ps k A - ps k B
end GeneralLinearForms.Local
