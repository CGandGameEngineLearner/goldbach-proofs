import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.Model.SetTheory.Source.ClosureSyntax
import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection
import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonProjectionLift
import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullShortNumberingHitBound
import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitStableTailMaps
import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreNonrootMeasureGeneratedPower
import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseCrossCodeBranchTransport
import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedStageChoiceTable
import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullCofinalSeedEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalCollapseLowRows

theorem Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {stages candidates robust rowBound indexBound pointBound extenderBound τ : M.Domain},
    (∀ i, M.mem i indexBound → M.IsOrdinal i) →
    (∀ {stage row row' i point point' ext ext' : M.Domain},
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d stage row candidates → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d stage row' candidates →
      YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row i point ext → YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row' i point' ext' → row = row') →
    ∃ bad active selected,
      (∀ point, M.mem point bad ↔ M.mem point pointBound ∧ M.IsCofinality I τ point) ∧
      (∀ stage, M.mem stage active ↔ M.mem stage stages ∧
        ∃ row, M.mem row rowBound ∧ M.mem row robust ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d stage row candidates ∧
          ∃ i, M.mem i indexBound ∧ ∃ point, M.mem point pointBound ∧
            ∃ ext, M.mem ext extenderBound ∧ YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row i point ext ∧
              ¬ M.mem point bad) ∧
      M.IsSetFunctionFromTo I selected active rowBound ∧
      (∀ stage row, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d stage row selected ↔
        M.mem stage active ∧ M.mem row rowBound ∧ M.mem row robust ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d stage row candidates ∧
        ∃ i, M.mem i indexBound ∧ ∃ point, M.mem point pointBound ∧
          ∃ ext, M.mem ext extenderBound ∧ YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row i point ext ∧
            ¬ M.mem point bad ∧
            ∀ j, M.mem j indexBound →
              ¬ (M.mem j i ∧ ∃ r, M.mem r rowBound ∧ M.mem r robust ∧
                YesMetaZFC.SetTheory.InnerModel.Rd_entry_d stage r candidates ∧ ∃ p, M.mem p pointBound ∧
                  ∃ e, M.mem e extenderBound ∧ YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r j p e ∧ ¬ M.mem p bad)) ∧
      (∀ stage row, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d stage row selected →
        ∃ i point ext, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d stage row candidates ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row i point ext ∧ ¬ M.IsCofinality I τ point) := by
  intro M Z I stages candidates robust rowBound indexBound pointBound extenderBound τ ordinalIndices uniqueIndex
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_stage_tau_restricted_choice_table_l Z ordinalIndices uniqueIndex
