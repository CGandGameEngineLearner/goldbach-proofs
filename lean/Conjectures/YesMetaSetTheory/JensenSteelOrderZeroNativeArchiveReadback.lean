import Conjectures.YesMetaSetTheory.JensenSteelFirstActiveMoveArchive
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_DerivedCommonPoint
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_RelativeReflectionHullClosure
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_CoverReflectedCofinality
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_CoverReflectedMeasure
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_PhalanxCoverAppendExchange
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_PhalanxCoverAppendStability
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_BranchPrefixClosure
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_MaximalBranch
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_SuccessorPaths
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_SelectedPathTotal
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_WeakBranchResponse
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_WeakBranchRule
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_WeakBranchPartialMaps
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroLengthFromNativeRow
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroNativeArchiveImage
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsCommonSupportFormula
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitDegreeFromCommonTail
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessStrictShortNativeSupport
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseCompiledOriginalSkolemRule
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootShortCofinalSource
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFiniteDependencyTree

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω Ω μ K X R U Y A₀ B₀ j frow fν fF row ν F ℓ : M.Domain}
    (owner : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R)
    (cert : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (collapse : YesMetaZFC.SetTheory.Wc_iso_d cert.C cert.T Y cert.F)
    (realizer : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X A₀ Y B₀ j)
    (hA₀X : M.mem A₀ X) (hU : M.mem U X)
    (hrowG : M.mem frow cert.G) (hνG : M.mem fν cert.G) (hFG : M.mem fF cert.G)
    (rowValue : ∃ b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d frow b cert.p ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b row cert.F)
    (νValue : ∃ b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d fν b cert.p ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b ν cert.F)
    (FValue : ∃ b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d fF b cert.p ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b F cert.F)
    (rowInArchive : M.mem row B₀) (hνΩ : M.mem ν Ω) (targetTag : YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row ν μ F)
    (hℓY : M.mem ℓ Y) (hμℓ : M.mem μ ℓ)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ ℓ Y F),
    ∃ D zero graph, M.mem D U ∧ M.mem D X ∧ M.MemberSubset D μ ∧
      (∀ z, ¬ M.mem z zero) ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_order_zero_internal_measure_graph_d I zero ω X D A₀ frow fν fF graph ∧
      ∀ ξ G, M.mem ξ D → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ξ G fF →
        ∃ L, M.mem L X ∧ M.mem ξ L ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_archive_column_length_d G L := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_order_zero_total_row_native_archive_readback_l
