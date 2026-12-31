import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroOneGeneratorReduction
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullCriticalRestrictionRows
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitCoreNativeActiveTerminal
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyBranchAttemptBoundedReflection
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxMeasureAgreementBelowSuccessor
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedLeastOriginalRow
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullEqualsDef
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalResidentStageCoverage

theorem Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain},
    M.IsOmega ω →
    M.IsRegularCardinal I Ω →
    M.IsRegularCardinal I τ →
    M.mem ω Ω →
    M.mem τ Ω →
    YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω X →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X Ω τ allowed X →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X Ω τ allowed base →
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ J X R →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_largest_cardinal_d Z X γ →
    YesMetaZFC.SetTheory.Internal.Smem_d I c X R →
    M.IsSetFunctionFromTo I K D X →
    YesMetaZFC.SetTheory.Internal.Ssk_d I ω c X p C S T₀ D₀ K₀ →
    M.MemberSubset T₀ T →
    (∀ a x, M.PairMember I a x K₀ → M.PairMember I a x K) →
    ∃ U Γ H B F,
      (∀ A, M.mem A U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X Ω τ allowed A) ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I Ω τ allowed Γ ∧
      M.MemberSubset Γ base ∧
      YesMetaZFC.SetTheory.Fc_hull_d I ω X T K Γ H ∧
      (∀ x, M.mem x H ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω X T K U x) ∧
      M.TransitiveSet B ∧
      YesMetaZFC.SetTheory.Mc_iso_d H B F ∧
      ∀ x, M.mem x Ω → M.mem x B := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_collapsing_hull_equals_def_contains_ordinals_l
