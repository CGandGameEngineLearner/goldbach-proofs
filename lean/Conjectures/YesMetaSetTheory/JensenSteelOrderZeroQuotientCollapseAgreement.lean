import YesMetaZFC.SetTheory.Collapse.RelationBounded
import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.IterationFrameCoreExtension
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroActualQuotientCollapse
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullCriticalCopyAlignment
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessStableTailTerminalChoice
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreDifferentOwnerNondropMeasureReturn
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseCommonStageTransport
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedOriginalRowRegistration
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullDefinableDecoder
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalLowFamilyFromBoundedCodes

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {C T N W Y Y' F G k : M.Domain},
  M.IsSetBijectionFromTo (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) k C N →
  (∀ x y x' y', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' k → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y y' k →
    (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y T ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y' W)) →
  YesMetaZFC.SetTheory.Wc_iso_d C T Y F → YesMetaZFC.SetTheory.Wc_iso_d N W Y' G →
  Y = Y' ∧ ∀ x x' y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x x' k →
    (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y F ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x' y G) := by
  intro M Z C T N W Y Y' F G k bij relation left right
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_wc_iso_equal_under_bijection_l Z bij relation left right
