import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.LetILarge
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.ConstantH
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.LamIdentityAbcStatementCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.ArithmeticCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.SizeHeight
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.Rules
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.DepthSuccLeSucc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.Elim
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.DetRemMap
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.AbcInequality

namespace Arithmetic.AbcPolynomialMethod

variable (subfieldIff : DepCardCondition logSqrtLog) (lifts : E.WidthExponentTheory.MaxLogCondition)
include subfieldIff lifts

theorem uniformPrimeVanishing_of_lifting_inputs : RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion (towerConstantsSize arithmeticInProof_7) :=
  cardCondition_9 WittCoordinateVanishing.arithmeticInProof_46 @subfieldIff cardLeSelfPow ExplicitBounds.AtomDepTheory_2.letILarge ExplicitBounds.IntegerPointReduction.constantHInProof
    (arithmeticCondition_19 maxUnfold (arithmeticCondition_10 @lifts))

theorem abcStatementAbcInequality
    (idealMembership : ∀ B, RationalAbc.UniformCriterionBudget IntegerPrimeVanishingCriterion B → ∀ j, 2 ≤ j → RationalAbc.LogRadicalBoundAbove j (RationalAbc.logRadicalCutoff B j))
    (size : RationalAbc.SizeDepthCondition) (nat : RationalAbc.NaturalInequalityAtOfLogRadicalBound) (h : RationalAbc.AbcStatementTowerCondition_3) :
    AbcStatement.AbcInequality ∧ AbcStatement.LogarithmicRadicalBound :=
  have above := idealMembership _ (uniformPrimeVanishing_of_lifting_inputs @subfieldIff @lifts)
  ⟨abcStatementNaturalInequalityAt above (sizeHeight size depthSuccLeSucc) nat, fun a b c ha hb hab e hc hl => by
    simpa using towerIdealMembership above (sizeHeight size depthSuccLeSucc) h a b c ha hb hab e hc (by simpa using hl)⟩

theorem abcStatementExplicitRelativeAbc (towerImpl : LamIdentityAbcStatementCondition_2) : AbcStatement.ExplicitRelativeAbc := fun d t F _ _ hF x h0 h1 =>
  (abcStatementRelativeInequalityAt (ChartVanishingPolynomial.detRemMap WittCoordinateVanishing.elim) (uniformPrimeVanishing_of_lifting_inputs @subfieldIff @lifts) d t F hF x h0
    h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (towerImpl d t))
      (zero_le_one.trans (ExplicitBounds.oneLeArithmetic F))))

end Arithmetic.AbcPolynomialMethod
