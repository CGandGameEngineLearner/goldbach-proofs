import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasuredCoordinateNormalization
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalCopyNativeRestrictionGraph
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassiveConeFromActualPrefix
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapsingActualInitialCut
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapsedAttemptRelation
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxFirstRootMeasureObjectReturn
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedArchiveWitnessRecovery
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalBoundedDescriptionPayload

theorem Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l V
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω Ω τ μ X allowed T D K base c R p C S T₀ D₀ K₀ J : M.Domain},
    M.IsOmega ω →
    M.IsRegularCardinal I Ω →
    M.IsRegularCardinal I τ →
    M.mem ω Ω →
    M.mem τ Ω →
    YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω X →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X Ω τ allowed X →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X Ω τ allowed base →
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω J X R →
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_largest_cardinal_d Z X μ →
    M.IsCofinality I τ μ →
    YesMetaZFC.SetTheory.Internal.Smem_d I c X R →
    M.IsSetFunctionFromTo I K D X →
    YesMetaZFC.SetTheory.Internal.Ssk_d I ω c X p C S T₀ D₀ K₀ →
    M.MemberSubset T₀ T →
    (∀ a x, M.PairMember I a x K₀ → M.PairMember I a x K) →
    ∃ U Q Γ H B F j e R',
      (∀ A, M.mem A U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω X T K U x) ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I Ω τ allowed Γ ∧ M.MemberSubset Γ base ∧
      YesMetaZFC.SetTheory.Fc_hull_d I ω X T K Γ H ∧ (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) ∧
      M.TransitiveSet B ∧ YesMetaZFC.SetTheory.Mc_iso_d Q B F ∧
      (∀ x y, M.PairMember I y x j ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y F) ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I e B R' ∧ YesMetaZFC.SetTheory.Internal.Smap_d I ω e c B X j ∧
      YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω B ∧
      (∀ B' F', M.TransitiveSet B' → YesMetaZFC.SetTheory.Mc_iso_d Q B' F' → (B = B' ∧ F = F')) ∧
      H = Q ∧
      ((∀ α, M.mem α τ → M.mem α Q ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α α F ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α α j) ∨
        ∃ κ η image,
          M.mem κ τ ∧ M.mem κ η ∧
          YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cofinality_d X η μ ∧
          M.IsCofinality I τ η ∧ (τ = η ∨ M.mem τ η) ∧ ¬ M.mem κ Q ∧
          (∀ α, M.mem α κ → M.mem α Q ∧
            YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α α F ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α α j) ∧
          YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I B j κ image ∧ M.mem κ image ∧
          ∀ s t, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s t j →
            ∀ i y, M.mem i κ → M.mem y κ →
              (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y t ↔
                YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i y s)) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_collapsing_actual_initial_cut_l
