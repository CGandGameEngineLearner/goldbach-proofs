import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.ComparisonSupport_ThickHullGapCollapseCriticalExtender
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.ComparisonSupport_CoverLeastWitnessOrdinalSelection
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.ComparisonSupport_CoverLeastWitnessTreeCoordinateBound
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroDiagonalSmallnessFromMeasure
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalLowCrossingBoundFromOriginalRanks
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitCopyRowsFromPrefixSquares
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessMinimalPrefixNesting
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseArchiveRowIndexedResidency
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseCoveredCutFromActualGenerators
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCoverNumberingActualStageHistory
import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootOwnerDomainFromOriginalTrace

theorem Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  ∀ {ω c d X Y R S rootMap owner ownerImageSet cut imageCut κ : M.Domain}
    (hω : M.IsOmega ω)
    (root : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) c X R) (tip : YesMetaZFC.SetTheory.Internal.Smem_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) d Y S)
    (map : YesMetaZFC.SetTheory.Internal.Smap_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω c d X Y rootMap)
    (ownerTransitive : M.TransitiveSet owner)
    (cutOwner : M.mem cut owner)
    (cutEdge : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d cut imageCut rootMap)
    (κImage : M.mem κ imageCut)
    (ownerImage : YesMetaZFC.SetTheory.Ev_image_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) rootMap owner ownerImageSet)
    (pointNotImage : ¬ M.mem κ ownerImageSet),
    ¬ ∃ preimage, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d preimage κ rootMap := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_old_root_owner_image_global_row_miss_of_bound_l
