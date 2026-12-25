import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleRootAckCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ScalarColumnImageDistCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ExplicitBoundsCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.MCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleExpCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleMCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleSizesCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleRootAckCondition2

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.SubalgebraDifferentiableOnCondition

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

def DistConditionMConditionCondition : Prop :=
  SubmoduleExpCondition_6 ∧ SubmoduleExpCondition_9 ∧ SubmoduleMatrixCondition_23 ∧ ScalarColumnImageDistCondition ∧ SubmodulePrimesCondition_7 ∧
      PrimesSubmoduleCondition_2 ∧ ExtIffCondition ∧ SubmoduleSizesCondition_4 ∧ SubmoduleSizesCondition_3 ∧
      ExplicitBoundsCondition_10 ∧
  SubmodulePrimesSubmoduleCondition_2 ∧ SubmodulePrimesSubmoduleCondition_3 ∧ LocSubgroupEquivCondition_2 ∧ SubgroupEquivLocCondition_3 ∧ SubmodulePrimesSubmoduleCondition ∧ DistCondition_7 ∧
      DistCondition_8 ∧ PrimesZModCondition ∧ SubmodulePrimesSubmoduleCondition_4 ∧ MCondition ∧
  SubmoduleCondition_76 ∧ SubmoduleRangeCondition_2 ∧ SubmoduleExpCondition_8 ∧ SubmoduleExpCondition_14 ∧
      SubmoduleCondition_64 ∧ SubmoduleCondition_63 ∧ SubmoduleMCondition_5 ∧ SubmoduleMCondition_6 ∧
      SubmoduleCondition_72 ∧ PrimesResCondition_2 ∧ SubmoduleMCondition_7 ∧ SubgroupEquivSupportMonomial_2 ∧ SupportMonomialCondition_7

theorem leRflHyPrimes : DistConditionMConditionCondition :=
  ⟨oneLePowPos, leRfl_26, leRflCast, hyPrimes, hEAddNonneg,
    matrixLam, sqSqrtMaxLe, hZNonnegLiftSpec, hcardErr,
    lamZMod, explicitBounds_54, liftDistBound, eIdentityHE, explicitBounds_76, submoduleCondition_33,
    distCondition_2, distCondition_4, leRfl_16, hyHyPrimes, mCondition,
    submoduleCondition_39, dsimpLam, hunitFilterPrimes_2, hunitFilterPrimes,
    submoduleCondition_40, submoduleCondition_41, submoduleMCondition, submoduleMCondition_3,
    submoduleCondition_42, distLeMul_56, submoduleMCondition_2, explicitBounds_78, smulLeOfEq_2⟩

def ExplicitBoundsCondition_35 : Prop :=
  SubmoduleRootAckCondition_2 ∧ SubmoduleRootAckCondition

theorem explicitBounds_84 : ExplicitBoundsCondition_35 :=
  ⟨hcardExpBound, hcardCastNonneg_2⟩

end ExplicitBounds.SubalgebraDifferentiableOnCondition
