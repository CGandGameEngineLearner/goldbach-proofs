import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredCoordinateFunctor
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalLowGraphInCodeModel
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessActualMergePrefixOrigin
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCoverSuccessorCollapsingSource
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreInductiveJensenCut
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseThickContinuity
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableWeaselSelection
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyBadTreeAttemptNativeCode
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxFirstRootLateMeasureObject
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedOriginalCandidateCoverage
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalResidentAcrossStages

theorem Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω c e X R B R' j len δ Δ Γ ΓB s : M.Domain},
    M.IsOmega ω → M.TransitiveSet B → M.TransitiveSet X →
    YesMetaZFC.SetTheory.Internal.Smem_d I e B R' →
    YesMetaZFC.SetTheory.Internal.Smem_d I c X R →
    YesMetaZFC.SetTheory.Internal.Smap_d I ω e c B X j →
    YesMetaZFC.SetTheory.Ev_image_d I j ΓB Γ →
    M.MemberSubset ΓB B → M.mem s B →
    M.IsCofinalOrdinalSequence I s len δ →
    (∀ i x, M.mem i len → M.PairMember I i x s → M.mem x ΓB) →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d δ Δ j →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d len len j →
    (∀ i, M.mem i len → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i i j) →
    M.IsCofinality I len δ →
    YesMetaZFC.SetTheory.Ideal.Oc_acc_d Γ Δ ∧ M.IsCofinality I len Δ := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_collapsing_cofinal_sequence_image_acc_l
