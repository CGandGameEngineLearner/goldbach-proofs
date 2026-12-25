import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleExpCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.DisjointDependsOnCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubgroupEquivCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.NeZeroSubmoduleCondition

noncomputable section
namespace ExplicitBounds

def SubmoduleConditionDisjointCondition : Prop :=
  SubmoduleCondition_67 ∧ SubmoduleCondition_65 ∧ SubmoduleSubgroupEquivCondition_13 ∧
  SubmoduleLocCondition_9 ∧ SubmoduleCondition_66 ∧ SubmoduleExpCondition_11 ∧ SubmoduleDependsOnCondition_5 ∧
  DisjointCondition_2 ∧ DisjointDependsOnCondition ∧ SubmoduleSubgroupEquivCondition_14 ∧ SubgroupEquivSubmoduleCondition_3 ∧
  DependsOnSubgroupEquivCondition ∧ LocSubgroupEquivCondition ∧ SubgroupEquivLocCondition_4 ∧ SubmoduleExpCondition_10 ∧ NeZeroSubmoduleCondition_18 ∧
  NeZeroSubmoduleCondition_15 ∧ NeZeroSubmoduleCondition_21 ∧ NeZeroSubmoduleCondition_14 ∧ NeZeroSubmoduleCondition_16 ∧ NeZeroSubmoduleCondition_22 ∧
  NeZeroSubmoduleCondition_19 ∧ NeZeroSubmoduleCondition_20 ∧ SubmoduleCondition_70 ∧ ZSubmoduleCondition_2 ∧ NeZeroSubmoduleCondition_2 ∧ NeZeroSubmoduleCondition_17 ∧
  SubmoduleCondition_74 ∧ SubmoduleExpCondition_13 ∧ SubgroupEquivCondition_3

theorem submoduleConditionLocMeasure : SubmoduleConditionDisjointCondition :=
  ⟨submoduleCondition_16, submoduleCondition_25, locMeasure,
    measureRealBound, submoduleCondition_11, keyRealBound, inlInrAbsNonneg_2,
    disjointCondition, submoduleFinrankCondition, submoduleLeOfEqOfLe,
    explicitBounds_63, hZDependsOn_2, hZRealBound,
    analyticAtLoc, measureBoundMeasure, explicitBounds_74,
    finsuppIdentityZMod, addBoundAddLeAdd, locZMod, pushNotInProof_5,
    polynomialZMod, hbExistsRightInv, hELoc_2, submoduleCondition_13,
    zSubmoduleCondition, explicitBounds_70, zModAddMonoidHom_2, submoduleCondition_30, keyMemComplSingletonIff,
    hZAddBound⟩

end ExplicitBounds
