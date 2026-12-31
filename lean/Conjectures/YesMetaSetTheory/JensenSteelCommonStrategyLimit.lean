import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroCriticalCoordinate
import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroInternalMeasureSelection
import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsInitialSegmentCopy
import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCommonLimitCollapseProduction
import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessFirstPassiveMoveAgreement
import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseLowHullRangeProduction
import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootFixedSkolemDomainProduction
import Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapClosurePointRankReflect

theorem Conjectures.YesMetaSetTheory.JensenSteelCommonStrategyLimit :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω a s t δ b B c X S d Y T : M.Domain} {v w : Fin 11 → M.Domain}
    (lower : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_row_d Z ω a s v) (upper : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_tree_row_d Z ω a t w)
    (δv : M.mem δ (v 0)) (δw : M.mem δ (w 0)) (limit : M.IsLimitOrdinal δ)
    (lowerBranch : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d δ (v 1) b) (upperBranch : YesMetaZFC.SetTheory.LargeCardinal.It_branch_d δ (w 1) b)
    (tail : M.MemberSubset B b)
    (cofinal : ∀ i, M.mem i δ → ∃ j, M.mem j B ∧ (i = j ∨ M.mem i j))
    (oldModels : ∀ i e, M.mem i B → (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i e (v 2) ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i e (w 2)))
    (oldMaps : ∀ i j f, M.mem i B → M.mem j B → (YesMetaZFC.SetTheory.LargeCardinal.It_map_d (v 3) i j f ↔ YesMetaZFC.SetTheory.LargeCardinal.It_map_d (w 3) i j f))
    (lowerLegs : ∀ i, M.mem i B → ∃ f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d (v 3) i δ f)
    (upperLegs : ∀ i, M.mem i B → ∃ f, YesMetaZFC.SetTheory.LargeCardinal.It_map_d (w 3) i δ f)
    (lowerRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d δ c (v 2)) (upperRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d δ d (w 2))
    (lowerModel : YesMetaZFC.SetTheory.Internal.Smem_d I c X S) (upperModel : YesMetaZFC.SetTheory.Internal.Smem_d I d Y T)
    (lowerTrans : M.TransitiveSet X) (upperTrans : M.TransitiveSet Y)
    (lowerCoverage : YesMetaZFC.SetTheory.LargeCardinal.It_limit_d (v 1) (v 2) (v 3) δ)
    (upperCoverage : YesMetaZFC.SetTheory.LargeCardinal.It_limit_d (w 1) (w 2) (w 3) δ),
    ∃ J U p H R q C V e r,
      YesMetaZFC.SetTheory.LargeCardinal.It_system_d B J (v 2) (v 3) U p H R ∧
      YesMetaZFC.SetTheory.Internal.Di_limit_d U p H R q C V ∧ YesMetaZFC.SetTheory.Internal.Di_classes_d U H q ∧
      YesMetaZFC.SetTheory.Wc_iso_d C V X e ∧ YesMetaZFC.SetTheory.Wc_iso_d C V Y e ∧
      (∀ u y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u y r ↔ ∃ k, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d u k q ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k y e) ∧
      c = d ∧ (∀ z, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d δ z (v 2) ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d δ z (w 2)) ∧
      (∀ i f, M.mem i B → (YesMetaZFC.SetTheory.LargeCardinal.It_map_d (v 3) i δ f ↔ YesMetaZFC.SetTheory.LargeCardinal.It_map_d (w 3) i δ f)) ∧
      ∃ i f, M.mem i B ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d (v 3) i δ f ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d (w 3) i δ f ∧ YesMetaZFC.SetTheory.LargeCardinal.It_project_d r i f := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_least_witness_common_limit_collapse_production_l
