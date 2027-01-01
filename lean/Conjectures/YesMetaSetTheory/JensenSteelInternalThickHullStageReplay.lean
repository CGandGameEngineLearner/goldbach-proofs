import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoverReflectedCofinalityPullback
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_LocalCoreTerminalCriticalBridge
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_LocalCorePrefixSplice
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_LocalCorePrefixRepresentation
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_LocalCoreInductiveInitialSegmentCoherence
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoverComparisonSynchronous
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalNameNumber
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalNameTruth
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalNameTransport
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalNumberedEvaluation
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalFirstPresentation
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalEvaluation
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalPowerCode
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalFinite
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalCommonLayer
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalFirstCommonLayer
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalFromComparison
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeTotalRowLocality
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroOldMeasureResidency
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsNativeNormalCopyStep
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitCoverageFromOriginalPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalNumberingFromSoundProjection
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreInductiveCutFromNativeComparison
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootNativeCofinalLengthDischarge
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapInternalDependencyLabelReplay

theorem Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω source X point C S T D K seed hull trace value nodes active ranks rows x rowKey J : M.Domain},
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_internal_finite_dependency_d I
      ω source X point T D K seed hull trace value nodes active ranks rows →
    YesMetaZFC.SetTheory.Internal.Ssk_d I ω source X point C S T D K →
    M.PairMember I x rowKey rows →
    YesMetaZFC.SetTheory.Fc_closed_d I ω T K J →
    ∃ stage arity args label, M.PairMember I x stage ranks ∧
      (∃ a i, M.mem a C ∧ M.mem i ω ∧ I.Codes label a i ∧
        ((∃ f g, M.mem arity ω ∧ M.IsSetFunctionFromTo I args arity X ∧
          YesMetaZFC.SetTheory.Internal.Senv_fill_d I ω point arity args f ∧
          YesMetaZFC.SetTheory.Internal.Senv_update_d I f i x g ∧
          YesMetaZFC.SetTheory.Internal.Satisfies_d I ω source a g) ∨
        (¬ ∃ y, M.mem y X ∧ YesMetaZFC.SetTheory.Internal.Ssk_wit_d I ω source X point a i args y) ∧
          x = point)) ∧
      ((∀ j, M.mem j stage → ∀ y, M.PairMember I y j ranks → M.mem y J) → M.mem x J) := by
  intro M V I ω source X point C S T D K seed hull trace value nodes active ranks rows x rowKey
    J dependency skolem entry closed
  obtain ⟨stage, previous, previousSet, arity, args, label, row⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_internal_label_certificate_l V dependency skolem entry
  refine ⟨stage, arity, args, label, row.stageRank, ?_, ?_⟩
  · exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_internal_label_formula_read_l V row
  · intro earlier
    exact (YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_internal_label_stage_step_l V row earlier closed).2
