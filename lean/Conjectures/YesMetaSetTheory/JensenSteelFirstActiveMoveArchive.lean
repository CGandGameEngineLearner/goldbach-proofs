import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasureGraph
import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.ComparisonSupport_CoverComparisonCommonThickness
import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.ComparisonSupport_CoverComparisonCofinalRestriction
import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSourceFamilyReadback
import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsShiftedFormulaTransport
import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCanonicalActiveArchive
import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessOriginalLimitMetadata
import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseCanonicalRuleFormula
import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootContinuousLimitCrossing
import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFiniteCompositionFromFirstRow

theorem Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω a s t i j k c d X R Y S K J A B l m leftRows rightRows : M.Domain}
    {old v w : Fin 11 → M.Domain}
    (oldRow : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_row_d Z ω a j old)
    (lower : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_row_d Z ω a s v) (upper : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_row_d Z ω a t w)
    (height : old 0 = j) (lowerOld : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_restriction_d old v)
    (upperOld : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_restriction_d old w)
    (jv : M.mem j (v 0)) (jw : M.mem j (w 0)) (successor : M.SuccessorOf j i)
    (leftPred : YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (v 1) k j) (rightPred : YesMetaZFC.SetTheory.LargeCardinal.It_pred_d (w 1) k j)
    (ownerRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c (old 2)) (parentRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k d (old 2))
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω K X R) (parent : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω J Y S)
    (ownerMem : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (parentMem : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (powers : YesMetaZFC.SetTheory.Internal.Sc_power_d X)
    (source : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i A (old 10))
    (lowerStep : YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω (v 1) (v 2) (v 3) (v 4) i j)
    (upperStep : YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω (w 1) (w 2) (w 3) (w 4) i j)
    (lowerNative : YesMetaZFC.SetTheory.LargeCardinal.Steel_indexed_application_d ω (v 2) (v 4) (v 10) leftRows i l)
    (upperNative : YesMetaZFC.SetTheory.LargeCardinal.Steel_indexed_application_d ω (w 2) (w 4) (w 10) rightRows i m)
    (lowerFirst : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_first_disagreement_d A B l)
    (upperFirst : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_first_disagreement_d A B m)
    (single : ∀ index, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_single_index_d A index)
    (lowerFull : ∀ p κ ν F, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p (v 4) → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ν F →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ν (v 7) ∧ ¬ M.mem ν l)
    (upperFull : ∀ p κ ν F, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p (w 4) → YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ν F →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ν (w 7) ∧ ¬ M.mem ν m),
    (∀ p, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p (v 4) ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i p (w 4)) ∧
    (∀ b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j b (v 2) ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d j b (w 2)) ∧
    (∀ f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d (v 3) k j f ↔ YesMetaZFC.SetTheory.LargeCardinal.It_map_d (w 3) k j f) ∧
    (∃ ν, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ν (v 7) ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i ν (w 7)) ∧
    (∀ h, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d h j (v 1) ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d h j (w 1)) ∧
    (M.mem j (v 9) ↔ M.mem j (w 9)) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_least_witness_first_active_move_of_native_archive_l
