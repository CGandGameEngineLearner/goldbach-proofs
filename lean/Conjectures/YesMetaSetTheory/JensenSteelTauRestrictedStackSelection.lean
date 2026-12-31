import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeProjectionRepresentative
import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullTransportedNumberingBound
import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitBranchPredecessorSelection
import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonNonrootMeasureAbsorption
import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseSelectedBranchReconstruction
import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSelectedArchiveCriticalCofinalityInstance
import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullCanonicalEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalLowEnumerationFromCanonicalFamily

theorem Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {pending robust pointBound candidateRows τ : M.Domain},
    (∀ i, M.mem i pending → M.IsOrdinal i) →
    (∀ i, M.mem i pending →
      ∃ row point extender, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i row candidateRows ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row i point extender ∧ M.mem point pointBound) →
    ∃ bad available,
      (∀ point, M.mem point bad ↔ M.mem point pointBound ∧ M.IsCofinality I τ point) ∧
      (∀ i, M.mem i available ↔ M.mem i pending ∧ M.mem i robust ∧
        ∃ row point extender, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i row candidateRows ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row i point extender ∧ M.mem point pointBound ∧ ¬ M.mem point bad) ∧
      ((∃ i row point extender, M.mem i available ∧ M.IsOrdinal i ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i row candidateRows ∧ YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row i point extender ∧
        ¬ M.IsCofinality I τ point ∧
        ∀ j, M.mem j available → ¬ M.mem j i) ∨
      (∀ i, M.mem i pending → ¬ M.mem i robust ∨
        ∃ row point extender, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i row candidateRows ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row i point extender ∧ M.IsCofinality I τ point)) := by
  intro M Z I pending robust pointBound candidateRows τ candidateOrdinals candidateTotal
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_stage_tau_candidate_selection_l Z candidateOrdinals candidateTotal
