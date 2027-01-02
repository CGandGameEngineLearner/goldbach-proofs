import Conjectures.YesMetaSetTheory.JensenSteelShortUltrapowerImageDiagonal.LocalCoreInductiveWindowsFromOriginalStages
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonDisagreementIndex
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix


/-! # Complete rows and the common passive cut of two local archives

A fixed test window determines a completed measure graph when it contains the
support and test set of every positive query on either side. At a support on
one side, the top set of the original measure forces a component on the other.
Functionality and extensionality recover the entire component. The fixed
critical point then identifies the complete selected row. On the archived
range where this construction applies to co-present rows, the first sequence
disagreement is the first index occupied on just one side.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Positive tests of an original completed graph stay in the fixed part of
the copy. The source measure family supplies a top test for each component. -/
structure Js_local_core_archive_measure_tests_d (ω copy κ H : M.Domain) : Prop where
  pairs : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) H
  family : ∃ L X, Em_source_d ω κ L X H
  fixed : ∀ a U B, Rd_entry_d a U H → M.mem B U →
    Rd_entry_d a a copy ∧ Rd_entry_d B B copy

/-- The stage keys are read in the two fixed selected-row tables. The
queries are the fixed-coordinate part of the original archive comparison. -/
structure Js_local_core_archive_paired_queries_d
    (ω rows rows' copy index r κ H r' κ' H' : M.Domain) : Prop where
  read : ∃ stage stage', Rd_entry_d stage r rows ∧ Rd_entry_d stage' r' rows' ∧
    Rd_entry_d stage stage' copy ∧ ∀ a B, Rd_entry_d a a copy → Rd_entry_d B B copy →
      (Js_local_core_indexed_active_query_d rows stage index a B ↔
        Js_local_core_indexed_active_query_d rows' stage' index a B)
  critical_image : Rd_entry_d κ κ' copy
  critical_fixed : Rd_entry_d κ κ copy
  left_tests : Js_local_core_archive_measure_tests_d Z ω copy κ H
  right_tests : Js_local_core_archive_measure_tests_d Z ω copy κ' H'

/-- The original row edge and its two nested pairs give the critical-point
edge. The stage edge and query agreement are the output of
`js_local_core_original_active_queries_from_stage_archive_l`. -/
theoremₛ js_local_core_archive_paired_queries_of_copy_l
    {ω c d X R Y S copy rows rows' stage stage' index r κ H r' κ' H' : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y copy)
    (selected : Rd_entry_d stage r rows) (selected' : Rd_entry_d stage' r' rows')
    (leftTag : Rd_triple_d r index κ H) (rightTag : Rd_triple_d r' index κ' H')
    (rowImage : Rd_entry_d r r' copy) (criticalFixed : Rd_entry_d κ κ copy)
    (leftTests : Js_local_core_archive_measure_tests_d Z ω copy κ H)
    (rightTests : Js_local_core_archive_measure_tests_d Z ω copy κ' H')
    (answers : Rd_entry_d stage stage' copy ∧ ∀ a B, Rd_entry_d a a copy →
      Rd_entry_d B B copy → (Js_local_core_indexed_active_query_d rows stage index a B ↔
        Js_local_core_indexed_active_query_d rows' stage' index a B)) :
    Js_local_core_archive_paired_queries_d Z ω rows rows' copy index r κ H r' κ' H' := by
  obtain_dep ⟨p, inner, outer⟩ := leftTag
  obtain_dep ⟨p', inner', outer'⟩ := rightTag
  have rX := map.1.1.input_mem_of_pairMember rowImage
  obtain ⟨indexX, pX⟩ := outer.mem_l M tX rX
  obtain ⟨κX, HX⟩ := inner.mem_l M tX pX
  obtain_dep ⟨indexImage, _, indexEdge⟩ := map.1.1.2.2 index indexX
  obtain_dep ⟨pImage, _, pEdge⟩ := map.1.1.2.2 p pX
  obtain_dep ⟨κImage, _, criticalEdge⟩ := map.1.1.2.2 κ κX
  obtain_dep ⟨HImage, _, graphEdge⟩ := map.1.1.2.2 H HX
  have outerImage := (map.kpair_l Z hω tX tY source target rowImage indexEdge pEdge).mp outer
  have innerImage := (map.kpair_l Z hω tX tY source target pEdge criticalEdge graphEdge).mp inner
  have pEq := (kpair_injective_l M outerImage outer').2
  subst pImage
  have criticalEq := (kpair_injective_l M innerImage inner').1
  exact ⟨⟨stage, stage', selected, selected', answers.1, answers.2⟩,
    criticalEq ▸ criticalEdge, criticalFixed, leftTests, rightTests⟩

private theoremₛ js_local_core_archive_selected_query_read_l
    {rows stage r index κ H a B : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) rows)
    (entry : Rd_entry_d stage r rows) (tag : Rd_triple_d r index κ H) :
    Js_local_core_indexed_active_query_d rows stage index a B ↔
      ∃ U, Rd_entry_d a U H ∧ M.mem B U := by
  constructor
  · rintro ⟨p, ν, G, U, selected, code, component, test⟩
    have same := fn.2 stage p r selected entry
    subst p
    exact ⟨U, (code.unique_l tag).2.2 ▸ component, test⟩
  · rintro ⟨U, component, test⟩
    exact ⟨r, κ, H, U, entry, tag, component, test⟩

private theoremₛ js_local_core_archive_measure_graph_eq_l
    {ω copy κ κ' H H' : M.Domain}
    (left : Js_local_core_archive_measure_tests_d Z ω copy κ H)
    (right : Js_local_core_archive_measure_tests_d Z ω copy κ' H')
    (queries : ∀ a B, Rd_entry_d a a copy → Rd_entry_d B B copy →
      ((∃ U, Rd_entry_d a U H ∧ M.mem B U) ↔
        (∃ V, Rd_entry_d a V H' ∧ M.mem B V))) :
    H = H' := by
  have send {ν ν' G G' : M.Domain}
      (source : Js_local_core_archive_measure_tests_d Z ω copy ν G)
      (target : Js_local_core_archive_measure_tests_d Z ω copy ν' G')
      (carry : ∀ a B, Rd_entry_d a a copy → Rd_entry_d B B copy →
        ((∃ U, Rd_entry_d a U G ∧ M.mem B U) ↔
          (∃ V, Rd_entry_d a V G' ∧ M.mem B V)))
      (a U : M.Domain) (component : Rd_entry_d a U G) : Rd_entry_d a U G' := by
    obtain ⟨L, X, family⟩ := source.family
    obtain ⟨L', X', targetFamily⟩ := target.family
    obtain_dep ⟨_, D, _, _, _, measure⟩ := family.measure a U component
    obtain ⟨supportFixed, topFixed⟩ := source.fixed a U D component measure.base.top
    obtain ⟨V, targetComponent, _⟩ :=
      (carry a D supportFixed topFixed).mp ⟨U, component, measure.base.top⟩
    have equal : U = V := Z.1.eq_of_same_members U V (fun B => by
      constructor
      · intro hB
        have testFixed := (source.fixed a U B component hB).2
        obtain ⟨W, hW, measured⟩ := (carry a B supportFixed testFixed).mp ⟨U, component, hB⟩
        exact targetFamily.function a W V hW targetComponent ▸ measured
      · intro hB
        have testFixed := (target.fixed a V B targetComponent hB).2
        obtain ⟨W, hW, measured⟩ := (carry a B supportFixed testFixed).mpr ⟨V, targetComponent, hB⟩
        exact family.function a W U hW component ▸ measured)
    exact equal.symm ▸ targetComponent
  exact left.pairs.eq_of_pairMember_iff Z.1 right.pairs fun a U =>
    ⟨send left right queries a U,
      send right left (fun s B hs hB => (queries s B hs hB).symm) a U⟩

/-- Recover the two full selected triples. This also covers a short applied
payload, since every query and test here uses the completed graph in its
original selected-row table. -/
theoremₛ js_local_core_archive_paired_rows_eq_l
    {ω rows rows' copy index r κ H r' κ' H' : M.Domain}
    (leftFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) rows) (rightFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) rows')
    (copyFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) copy)
    (leftTag : Rd_triple_d r index κ H) (rightTag : Rd_triple_d r' index κ' H')
    (paired : Js_local_core_archive_paired_queries_d Z ω rows rows' copy index r κ H r' κ' H') :
    r = r' := by
  obtain ⟨stage, stage', selected, selected', _, queries⟩ := paired.read
  have graphEq := js_local_core_archive_measure_graph_eq_l Z paired.left_tests paired.right_tests
    (fun a B ha hB => (js_local_core_archive_selected_query_read_l Z leftFn selected leftTag).symm.trans
      ((queries a B ha hB).trans (js_local_core_archive_selected_query_read_l Z rightFn selected' rightTag)))
  have criticalEq := copyFn.2 κ κ κ' paired.critical_fixed paired.critical_image
  subst κ' H'
  obtain_dep ⟨p, inner, outer⟩ := leftTag
  obtain_dep ⟨p', inner', outer'⟩ := rightTag
  have pairEq := kpair_unique_l M Z.1 inner inner'
  subst p'
  exact kpair_unique_l M Z.1 outer outer'

/-- A completed Jensen index is occupied when its actual sequence has a row
at that index. The operation keys reside in the distinct selected-row tables. -/
def Js_local_core_archive_index_occupied_d (A i : M.Domain) : Prop :=
  ∃ r κ H, M.mem r A ∧ Rd_triple_d r i κ H

/-- Exactly one of the original sequences has a row at this index. -/
def Js_local_core_archive_missing_index_d (A B i : M.Domain) : Prop :=
  ¬ (Js_local_core_archive_index_occupied_d A i ↔ Js_local_core_archive_index_occupied_d B i)

/-- One pair of selected-row tables and one copy are used for both fixed
sequences throughout the bound. The archive read supplies paired queries
at each co-present row, with no occupancy requirement at other indices. -/
structure Js_local_core_original_archive_overlap_d (ω rows rows' copy A B bound : M.Domain) : Prop where
  left_function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) rows
  right_function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) rows'
  copy_function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) copy
  paired : ∀ i r κ H r' κ' H', M.mem i bound → M.mem r A → M.mem r' B →
    Rd_triple_d r i κ H → Rd_triple_d r' i κ' H' →
    Js_local_core_archive_paired_queries_d Z ω rows rows' copy i r κ H r' κ' H'

/-- Under the original common-query read, full-row disagreement is equivalent
to an occupied index with no row on its opposite side. In particular the
paired queries cannot conceal a different complete triple at that index. -/
theoremₛ js_local_core_archive_disagreement_iff_missing_index_l
    {ω rows rows' copy A B bound i : M.Domain}
    (overlap : Js_local_core_original_archive_overlap_d Z ω rows rows' copy A B bound)
    (hi : M.mem i bound) :
    Js_cover_sequence_disagree_d A B i ↔ Js_local_core_archive_missing_index_d A B i := by
  have eq {r κ H r' κ' H' : M.Domain}
      (left : M.mem r A) (right : M.mem r' B)
      (tag : Rd_triple_d r i κ H) (tag' : Rd_triple_d r' i κ' H') : r = r' :=
    js_local_core_archive_paired_rows_eq_l Z overlap.left_function overlap.right_function
      overlap.copy_function tag tag' (overlap.paired i r κ H r' κ' H' hi left right tag tag')
  constructor
  · rintro ⟨r, κ, H, tag, differs⟩ occupied
    rcases differs with ⟨left, absent⟩ | ⟨right, absent⟩
    · obtain ⟨p, ν, G, right, code⟩ := occupied.mp ⟨r, κ, H, left, tag⟩
      exact absent ((eq left right tag code).symm ▸ right)
    · obtain ⟨p, ν, G, left, code⟩ := occupied.mpr ⟨r, κ, H, right, tag⟩
      exact absent (eq left right code tag ▸ left)
  · intro missing
    classical
    by_cases left : Js_local_core_archive_index_occupied_d A i
    · have noRight : ¬ Js_local_core_archive_index_occupied_d B i :=
        fun right => missing ⟨fun _ => right, fun _ => left⟩
      obtain ⟨r, κ, H, hr, tag⟩ := left
      exact ⟨r, κ, H, tag, Or.inl ⟨hr, fun h => noRight ⟨r, κ, H, h, tag⟩⟩⟩
    · have right : Js_local_core_archive_index_occupied_d B i := Classical.byContradiction
        (fun noRight => missing ⟨fun h => (left h).elim, fun h => (noRight h).elim⟩)
      obtain ⟨r, κ, H, hr, tag⟩ := right
      exact ⟨r, κ, H, tag, Or.inr ⟨hr, fun h => left ⟨r, κ, H, h, tag⟩⟩⟩

/-- Return the greatest common passive cut inside the archive bound. In the
disagreement case its index is the actual first disagreement, and all smaller
indices have the same occupancy. The agreement is consumed by the Jensen
passive-initialSegment theorem at any actual layer of height at most this cut. -/
theoremₛ js_local_core_original_archive_common_passive_cut_l
    {ω rows rows' copy A B bound : M.Domain}
    (oBound : M.IsOrdinal bound)
    (overlap : Js_local_core_original_archive_overlap_d Z ω rows rows' copy A B bound)
    (indexedA : Je_seq_indexed_d A) (indexedB : Je_seq_indexed_d B) :
    ∃ η P,
      (η = bound ∨ M.mem η bound ∧ Js_cover_first_disagreement_d A B η ∧
        Js_local_core_archive_missing_index_d A B η) ∧
      (∀ i, M.mem i η → (Js_local_core_archive_index_occupied_d A i ↔
        Js_local_core_archive_index_occupied_d B i)) ∧
      Je_seq_passive_cut_d A η P ∧ Je_seq_passive_cut_d B η P ∧
      (∀ τ D, M.IsOrdinal τ → M.MemberSubset τ bound →
        Je_seq_passive_cut_d A τ D → Je_seq_passive_cut_d B τ D → M.MemberSubset τ η) ∧
      ∀ a V τ, M.IsOrdinal a → Ja_value_d A a V → Ra_height_d τ V → M.MemberSubset τ η →
        ∃ D C, Je_seq_passive_cut_d A τ D ∧ Je_seq_passive_cut_d B τ D ∧
          Ra_cut_d D V C ∧ Ra_cut_d A V C ∧ Ra_cut_d B V C ∧
          Ja_value_d D a V ∧ Ja_value_d B a V := by
  classical
  have least : ∃ η,
      (η = bound ∨ M.mem η bound ∧ Js_cover_first_disagreement_d A B η ∧
        Js_local_core_archive_missing_index_d A B η) ∧
      ∀ i r κ H, M.mem i η → Rd_triple_d r i κ H → (M.mem r A ↔ M.mem r B) := by
    by_cases gap : ∃ i, M.mem i bound ∧ Js_local_core_archive_missing_index_d A B i
    · obtain ⟨i, hi, missing⟩ := gap
      have differs := (js_local_core_archive_disagreement_iff_missing_index_l Z overlap hi).mpr missing
      obtain ⟨η, hη, first⟩ := js_cover_first_disagreement_l Z oBound ⟨i, hi, differs⟩
      exact ⟨η, Or.inr ⟨hη, first,
        (js_local_core_archive_disagreement_iff_missing_index_l Z overlap hη).mp first.differs⟩, first.below⟩
    · refine ⟨bound, Or.inl rfl, fun i r κ H hi tag => ?_⟩
      have noDiff : ¬ Js_cover_sequence_disagree_d A B i := fun diff =>
        gap ⟨i, hi, (js_local_core_archive_disagreement_iff_missing_index_l Z overlap hi).mp diff⟩
      exact ⟨fun h => Classical.byContradiction (fun hn => noDiff ⟨r, κ, H, tag, Or.inl ⟨h, hn⟩⟩),
        fun h => Classical.byContradiction (fun hn => noDiff ⟨r, κ, H, tag, Or.inr ⟨h, hn⟩⟩)⟩
  obtain ⟨η, stop, agree⟩ := least
  obtainₛ P, readP := ⟪r ∈ A | Je_seq_index_below_d(r, η)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have readRight : Je_seq_passive_cut_d B η P := by
    intro r
    refine (readP r).trans (and_congr_left fun low => ?_)
    obtain_dep ⟨i, hi, κ, H, tag⟩ := low
    exact agree i r κ H hi tag
  refine ⟨η, P, stop, ?_, readP, readRight, ?_, ?_⟩
  · intro i hi
    exact ⟨fun ⟨r, κ, H, hr, tag⟩ => ⟨r, κ, H, (agree i r κ H hi tag).mp hr, tag⟩,
      fun ⟨r, κ, H, hr, tag⟩ => ⟨r, κ, H, (agree i r κ H hi tag).mpr hr, tag⟩⟩
  · intro τ D oτ sub cutA cutB
    rcases stop with eq | ⟨hη, first, _⟩
    · exact eq.symm ▸ sub
    · have oη := oBound.mem hη
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oτ oη with eq | smaller | larger
      · subst τ
        exact fun _ h => h
      · exact oη.transitive τ smaller
      · obtain_dep ⟨r, κ, H, tag, diff⟩ := first.differs
        have low : Je_seq_index_below_d r τ := ⟨η, larger, κ, H, tag⟩
        have eq : M.mem r A ↔ M.mem r B := by
          refine ⟨fun h => ((cutB r).mp ((cutA r).mpr ⟨h, low⟩)).1,
            fun h => ((cutA r).mp ((cutB r).mpr ⟨h, low⟩)).1⟩
        exact (diff.elim (fun h => h.2 (eq.mp h.1)) (fun h => h.2 (eq.mpr h.1))).elim
  · intro a V τ oa layer height sub
    exact stacking_shared_passive_prefix_l Z oa layer height sub indexedA indexedB
      (fun i κ H r hi tag => agree i r κ H hi tag)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
