import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.DepthCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardRootAckLamSizesData

namespace Arithmetic.AbcPolynomialMethod
def arithmeticInProof_7 (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.WidthExponentTheory.maxInProof_5 n * 530)
end Arithmetic.AbcPolynomialMethod

noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open E ArithmeticProofFramework WidthExponentTheory

def LogCardCondition_4 : Prop := ∀ {A : ArithmeticGaussianGeometry} (d : ArakelovDegree A), d.NumberFieldAlgebraMapCondition 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((ExplicitBounds.maxInProof_18 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (maxInProof_5 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : ExplicitBounds.RootAckPrimesLogSizesData d n, ExplicitBounds.CardRootAckLamSizesData S (maxInProof_5 n) J t ∧
    ExplicitBounds.LogBoundLogScaleData n (maxInProof_5 n) (maxInProof_5 n * 530) S.rootAck J t ∧ S.sizes = 𝔖
def LogArithmeticCondition : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q → (Q * 3 ^ (100 * n ^ 2)) ^ (maxInProof_5 n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (maxInProof_5 n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def LamIdentityAbcStatementCondition : Prop := ∀ j : ℕ, 2 ≤ j → RationalAbc.logRadicalCutoff (towerConstantsSize arithmeticInProof_7) j ≤ AbcStatement.tower 2 (12 * j + 65)

def ArithmeticCondition_94 : Prop := MaxLogCondition → LogCardCondition_4
def ArithmeticCondition_125 : Prop := LogArithmeticCondition → LogCardCondition_4 → MaxIdentityOrderReductionCondition arithmeticInProof_7
def AbcStatementTowerCondition : Prop := RationalAbc.SizeDepthCondition → DepthCondition_2 → LamIdentityAbcStatementCondition

theorem cardCondition_9 (span : WittCoordinateVanishing.PrimeIsAlgClosedCondition WittCoordinateVanishing.arithmeticExplicitInequalities) (subfieldIff : DepCardCondition logSqrtLog)
    (cardIdentityDepHne : AbcStatementRelativeInequalityAt_3) (loc : AbcStatementRelativeInequalityAt) (evalDistinct_2 : RationalAbc.CardConditionCondition_2) {L : ℕ → ℕ → ℕ} (rule : MaxIdentityOrderReductionCondition L) :
    RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion (towerConstantsSize L) :=
  evalDistinct_2 _ (loc span _ (cardIdentityDepHne subfieldIff L rule))

section
variable (idealMembership : ∀ j, 2 ≤ j → RationalAbc.LogRadicalBoundAbove j (RationalAbc.logRadicalCutoff (towerConstantsSize arithmeticInProof_7) j)) (towerImpl : LamIdentityAbcStatementCondition)
include idealMembership towerImpl

theorem abcStatementNaturalInequalityAt (nat : RationalAbc.NaturalInequalityAtOfLogRadicalBound) (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (AbcStatement.tower 3 (12 * n + 90) : ℕ) :=
  nat n _ (12 * (n + 2) + 65) (towerImpl _ (by omega)) (idealMembership _ (by omega))

theorem towerIdealMembership (h : RationalAbc.AbcStatementTowerCondition_3) : RationalAbc.CoprimeLogbCondition (12 : ℕ) (78 : ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, towerImpl j hj, idealMembership j hj⟩
end

end Arithmetic.AbcPolynomialMethod
