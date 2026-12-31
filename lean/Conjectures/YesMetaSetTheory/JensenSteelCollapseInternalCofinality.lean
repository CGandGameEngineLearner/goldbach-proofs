import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredRepresentationLinearity
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalComparisonLowLift
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassivePrefixFullRestriction
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseInternalCofinality
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseThickPullback
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyBadTreeAttemptEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxFirstRootLocalityReadback
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedCandidateStageInput
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalResidentBoundedOrigin

theorem Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω c e X R B R' j domainW target : M.Domain},
    M.IsOmega ω → M.TransitiveSet B → M.TransitiveSet X →
    YesMetaZFC.SetTheory.Internal.Smem_d I e B R' →
    YesMetaZFC.SetTheory.Internal.Smem_d I c X R →
    YesMetaZFC.SetTheory.Internal.Smap_d I ω e c B X j →
    M.mem target B → M.mem target X →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d target target j →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d X domainW target →
    ∃ domainB graphB graphW,
      M.mem domainB B ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d B domainB target ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d domainB domainW j ∧
      M.mem graphB B ∧ M.mem graphW X ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d graphB graphW j ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cofinal_map_d graphB domainB target ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cofinal_map_d graphW domainW target := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_collapse_reflect_internal_cofinality_l
