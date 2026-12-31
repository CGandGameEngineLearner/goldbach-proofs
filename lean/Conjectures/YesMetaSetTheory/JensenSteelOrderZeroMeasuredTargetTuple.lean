import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredTargetTuple
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalComparisonSeparationSource
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassiveStrategyPrefixReadback
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseModelChoice
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyBadTreeAttemptCarrierProduction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxFirstRootMeasureSourceProduction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedOriginalOperationStageUniqueness
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalResidentQuerySourceProvenance

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ K X R U Y j μ' n γ : M.Domain},
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R →
    M.mem U X →
    ∀ (cert : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_ultrapower_d Z μ U X Y),
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d μ μ' j →
      M.mem n ω →
      YesMetaZFC.SetTheory.InnerModel.Fn0_d n μ' γ →
      ∃ a zero, YesMetaZFC.SetTheory.InnerModel.Fn0_d n cert.C a ∧
        (∀ i b y, M.mem i n → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i b a →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y γ → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b y cert.F) ∧
        Nonempty (YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_measured_finite_support_realization_d
          Z μ μ' X U cert.p cert.F cert.C n a γ zero) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_order_zero_measured_target_tuple_realization_l
