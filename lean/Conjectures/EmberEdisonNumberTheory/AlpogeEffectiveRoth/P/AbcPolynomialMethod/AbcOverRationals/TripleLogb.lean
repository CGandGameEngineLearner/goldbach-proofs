import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcOverRationals.EncodingVar
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcStatements.Tower
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryExistence.Diophantine.BinaryGaussianModel
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.DepDepIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.DepEx
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.TightDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.RationalPointApproximation.Ultralimits.DepFrames
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LogTpos2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.HzErr2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.LogPowBound2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.PowBoundLog2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.PrimeErrorTerms.CastNonnegLog2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcNullCertificates.PolynomialAlgebraLemmas
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.ETHl
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialCondition

namespace Arithmetic.RationalAbc
open E
def towerConstantsSize_2 (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def arithmeticInProof_16 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

def depthSize (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ depthSize j
def injOnDistinct (j : ℕ) : ℕ := 600 * j
def mvPolynomialIdentity (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def depthSizeSize (j : ℕ) : ℕ := 10 * mvPolynomialIdentity j * (2 * depthSize j + 5)
def sizeDepth (j : ℕ) : ℕ := 2 * depthSizeSize j + 77 * mvPolynomialIdentity j
def size (j : ℕ) : ℕ := minSize (injOnDistinct j) (sizeDepth j) (WittCoordinateVanishing.factorialInProof_5 2 (depth j) (sizeDepth j))
def logRadicalCutoff (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * injOnDistinct j + 5) 2 (depth j + 1) (size j) + 2
end Arithmetic.RationalAbc

noncomputable section
namespace Arithmetic.RationalAbc
open E ArithmeticProofFramework

def UniformCriterionBudget (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k → C ι κ φ n s k (F a s n k) (F a s n k)

def CardConditionCondition_2 : Prop := ∀ F, UniformCriterionBudget PairwiseIsCoprimeCondition F → UniformCriterionBudget IntegerPrimeVanishingCriterion (arithmeticInProof_16 F)

def CardConditionLogCondition_2 : Prop := ∀ h t : ℕ, 1000 ≤ t →
  ChartVanishingPolynomial.ParWidthFactorialBoundTestData 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t) (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * t / Real.log 2)
def DepthSizeDepthCondition : Prop := ∀ j : ℕ, 2 ≤ j → IsFirstStageAdmissible j (injOnDistinct j) (depth j) (depthSizeSize j) (sizeDepth j) ∧ 1000 ≤ mvPolynomialIdentity j ∧
  3 * injOnDistinct j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def CardConditionSizeCondition : Prop := CardConditionLogCondition_2 → DepthSizeDepthCondition → CardConditionFactorialCondition → PlaceCarrierPlaceCondition →
  ∀ B, UniformCriterionBudget IntegerPrimeVanishingCriterion B → ∀ j, 2 ≤ j → LogRadicalBoundAbove j (logRadicalCutoff B j)
def SizeDepthCondition : Prop := ∀ j : ℕ, 2 ≤ j → size j ≤ 2 ^ (48 * j * (depth j + 1))
def NaturalInequalityAtOfLogRadicalBound : Prop := ∀ n B x : ℕ, B ≤ AbcStatement.tower 2 x → LogRadicalBoundAbove (n + 2) B →
  AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (x + 1) : ℕ)
def CoprimeLogbCondition (A C : ℝ) : Prop := ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
  C < Real.logb 2 (Real.logb 2 (Real.logb 2 c)) → Real.log c - Real.log (AbcStatement.naturalRadical (a * b * c)) ≤
    A * Real.log c / (Real.logb 2 (Real.logb 2 (Real.logb 2 c)) - C)
def AbcStatementTowerCondition_3 : Prop := ∀ A C : ℕ, 0 < A → (∀ j, 2 ≤ j → ∃ B ≤ AbcStatement.tower 2 (A * j + C), LogRadicalBoundAbove j B) →
  CoprimeLogbCondition A (A + C + 1 : ℕ)

end Arithmetic.RationalAbc
