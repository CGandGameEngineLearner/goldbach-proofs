import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.ComparisonSupport_SpecialPhalanxCopySuccessorRows
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.TopExtender
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.ActivePredicate
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.PredicateWitnessHull
import Conjectures.YesMetaSetTheory.SharpMomegaActiveHullRunExists.ActiveHull
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActivePremouse
import Conjectures.YesMetaSetTheory.SharpMomegaIscWindowMeasureReadback.ActiveSequence
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroMeasureGraphObstruction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroTotalCandidateGeometry
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalDownstairsOriginalCopyMap
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCanonicalShortInputDomain
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitPredicateFromOriginalLegs
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootCofinalLengthFromNativeBound
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapDependencyFormulaReplay
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapInternalFiniteDependency

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderZeroTotalCandidateGeometry :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω Ω μ X E₀ A₀ Y E₁ B₀ A P j α row ν F ℓ : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω X E₀ Y E₁ j) (archiveEdge : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A₀ B₀ j)
    (cut : YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d B₀ Ω A) (oα : M.IsOrdinal α) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d P α Y)
    (sourceGeometry : ∀ r ν κ F, M.mem r A₀ → YesMetaZFC.SetTheory.InnerModel.Rd_triple_d r ν κ F →
    ∃ P S d L G, M.TransitiveSet P ∧ YesMetaZFC.SetTheory.InnerModel.Rd_closed_d P ∧ YesMetaZFC.SetTheory.Internal.Smem_d I d P S ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_local_d I ω P S κ L G ∧
      (∀ a V, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a V G → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a V F))
    (rowMem : M.mem row A) (tag : YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row ν μ F) (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ ℓ Y F),
  M.mem row Y ∧ M.mem ν Y ∧ M.mem F Y ∧ M.mem ℓ Y ∧ M.mem μ ℓ := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_order_zero_total_candidate_geometry_l
