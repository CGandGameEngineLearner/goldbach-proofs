import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CollapsingOrderZeroOmegaPrefix
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CollapsingOrderZeroPrefixCofinality
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoverCriticalDownstairsOriginalCopiedGraph
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoverLeastWitnessUpperActiveArchive
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalFiniteComparison
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortActualRepresentatives
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortBoundedRepresentative
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortCodeDiagonal
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortMemberCode
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortQueryClose
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortQueryRead
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortQueryTable
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortSharedRead
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.CoveringTerminalShortSmallPools
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.LocalCoreInductiveActiveRowsFromWindow
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.LocalCoreOldRootOppositeOwnerPrefix
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.StackNonuniversalBirthCore
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.StackNonuniversalBirthCoreCriticalPoint
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.StackNonuniversalReflectedSegment
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapCanonicalOldHullReplay
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapCanonicalRecordReplay
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapCanonicalSelection
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapCanonicalSelectionProgram
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapCanonicalSelectionReplay
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickHullGapInternalProgramJoin
import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.ThickRobustStationaryOriginalLowPattern

theorem Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω κ K W RW S H Y RY E F G μ ν ζ η lam cut P w z r t b T Q J Moves Seq Chosen
      N V A D π ran img lamBar a β Tree Models Maps Ops Applied Degrees Exchange Lengths Drop
      s c₀ rs d₀ rh j c B BRel d C CRel ρ p seed : M.Domain}
    (root : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K W RW) (limκ : M.IsLimitOrdinal κ)
    (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z W κ lam)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V) (reflect : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V D π)
    (atLam : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d lamBar lam π) (range : M.IsRangeOf I ran π)
    (cofinal : ∀ x, M.mem x lam → ∃ y, M.mem y ran ∧ M.mem y lam ∧ M.mem x y)
    (image : ∀ y, M.mem y img ↔ ∃ x, M.mem x lamBar ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y π)
    (union : M.IsUnionOf cut img)
    (oμ : M.IsOrdinal μ) (levelW : YesMetaZFC.SetTheory.InnerModel.Ja_value_d E μ W) (accW : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp E μ)
    (oν : M.IsOrdinal ν) (levelS : YesMetaZFC.SetTheory.InnerModel.Ja_value_d F ν S) (ordS : M.MemberSubset cut S)
    (oη : M.IsOrdinal η) (levelY : YesMetaZFC.SetTheory.InnerModel.Ja_value_d G η Y) (accY : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp G η)
    (beforeY : M.mem ζ η) (levelH : YesMetaZFC.SetTheory.InnerModel.Ja_value_d G ζ H)
    (rowsW : YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_indexed_d E) (rowsS : YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_indexed_d F) (rowsY : YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_indexed_d G)
    (passiveW : YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d E cut P) (passiveS : YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d F cut P)
    (left : YesMetaZFC.SetTheory.LargeCardinal.It_tree_d Z ω w b T Q J Moves) (zero : ∀ x, ¬ M.mem x r)
    (wModel : YesMetaZFC.SetTheory.Internal.Smem_d I w W RW) (yRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t z Q) (yModel : YesMetaZFC.SetTheory.Internal.Smem_d I z Y RY)
    (seq : M.IsSetFunction I Seq) (seqW : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d r E Seq) (seqY : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t G Seq)
    (stage : t = r ∨ ∃ i ell first,
      M.mem i t ∧ YesMetaZFC.SetTheory.LargeCardinal.Steel_indexed_application_d ω Q Moves Seq Chosen i ell ∧
      (∀ j l, M.mem j i → YesMetaZFC.SetTheory.LargeCardinal.Steel_indexed_application_d ω Q Moves Seq Chosen j l → False) ∧
      M.IsOrdinal first ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_cover_first_disagreement_d E F first ∧ (first = ell ∨ M.mem first ell))
    (retained : ∀ i ell, M.mem i t → YesMetaZFC.SetTheory.LargeCardinal.Steel_indexed_application_d ω Q Moves Seq Chosen i ell →
      (∀ j l, M.mem j i → YesMetaZFC.SetTheory.LargeCardinal.Steel_indexed_application_d ω Q Moves Seq Chosen j l → False) →
      M.IsLimitOrdinal ell ∧ M.MemberSubset ell W ∧ M.mem ell Y ∧
      ∃ D, YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d E ell D ∧ YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d G ell D ∧
        ∀ v g, M.mem v ell → M.mem g Y → ¬ M.IsSetInjectionFromTo I g ell v)
    (right : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a β Tree Models Maps Ops Applied Degrees Exchange Lengths Drop)
    (actual : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a Tree Models Maps Drop)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω Tree Models Maps Ops i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → YesMetaZFC.SetTheory.LargeCardinal.It_limit_d Tree Models Maps s)
    (sources : ∀ i e, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i e Models → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω e)
    (literal : ∀ i e, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i e Models → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I e)
    (second : M.SuccessorOf a r)
    (firstExchange : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d Tree Ops Exchange) (atκ : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d r κ Exchange)
    (sRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a c₀ Models) (sModel : YesMetaZFC.SetTheory.Internal.Smem_d I c₀ S rs)
    (hRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s d₀ Models) (hModel : YesMetaZFC.SetTheory.Internal.Smem_d I d₀ H rh) (last : YesMetaZFC.SetTheory.LargeCardinal.It_map_d Maps a s j)
    (sourceTrace : YesMetaZFC.SetTheory.InnerModel.Ra_cut_d F S B) (targetTrace : YesMetaZFC.SetTheory.InnerModel.Ra_cut_d G H C)
    (sx : YesMetaZFC.SetTheory.Internal.Spred_d I c S B BRel) (sy : YesMetaZFC.SetTheory.Internal.Spred_d I d H C CRel)
    (map : YesMetaZFC.SetTheory.InnerModel.Spred_s1map_d I c BRel d CRel j sx.1 sy.1)
    (sound : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_terminal_sound_projection_d Z ω κ F ν S c BRel ρ p seed), False := by
  intro M Z Kp I
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_terminal_finite_from_original_comparison_l M Z
