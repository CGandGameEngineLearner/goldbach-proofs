import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.LimitDiagram
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroCollapsedActualComponent
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullCommonCriticalCopyStep
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitCoreFromPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCorePredecessorMeasureSequenceRecovery
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCommonCofinalBranchExtension
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedConstructionRecognition
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullBoundedTargetEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalStageCodeRealization

theorem Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
  {ω c₀ α U₀ Q₀ G₀ E₀ B d X R P : M.Domain},
  YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ α U₀ Q₀ G₀ E₀ →
  M.IsLimitOrdinal α →
  YesMetaZFC.SetTheory.LargeCardinal.It_branch_d α U₀ B →
  YesMetaZFC.SetTheory.LargeCardinal.It_cone_d (YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)) ω B Q₀ G₀ d X R P →
    ∃ β U Q' G' e,
      M.SuccessorOf β α ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c₀ β U Q' G' E₀ ∧
      (∀ i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j U ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j U₀ ∨
        j = α ∧ (i = α ∨ M.mem i B)) ∧
      (∀ i c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q₀ ∨ i = α ∧ c = d) ∧
      (∀ i j f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' i j f ↔ YesMetaZFC.SetTheory.LargeCardinal.It_finish_d α G₀ P e i j f) ∧
      (∀ i j, M.mem j α → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j U ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j U₀)) ∧
      (∀ i c, M.mem i α → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q' ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q₀)) ∧
      (∀ i j f, M.mem j α → (YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' i j f ↔ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G₀ i j f)) ∧
      (∀ p, ¬ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α p E₀) ∧
      (∀ i j, M.mem j α → M.SuccessorOf j i →
        (YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω U Q' G' E₀ i j ↔ YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω U₀ Q₀ G₀ E₀ i j)) := by
  intro M Z ω c₀ α U₀ Q₀ G₀ E₀ B d X R P oldCore limit branch cone
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_least_witness_limit_top_core_of_prefix_l Z oldCore limit branch cone
