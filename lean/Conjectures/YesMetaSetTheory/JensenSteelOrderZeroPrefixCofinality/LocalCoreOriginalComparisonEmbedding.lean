import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonDisagreementIndex
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.TerminalComparison
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix


/-! # The original comparison in Jensen–Steel §6.1

The common passive cut is a lower bound for the first selected disagreement
of the original roots. The comparison's increasing indices transfer it to
every indexed application on the weasel side. The elementary map comes from
the selected second-root branch of the same phalanx comparison.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Bound the completed Jensen length of each indexed application on the
    original `W` side. A selected stage on either side can witness the first
    disagreement. The root readback identifies its two owner predicates. -/
theoremₛ js_local_core_original_w_indexed_length_ge_l
    {ω β H J zero one modelsW movesW ownersW chosenW ownersPhi
      seqW seqM passive α : M.Domain}
    (oα : M.IsOrdinal α)
    (clock : Js_cover_disagreement_clock_d Z β H J)
    (rootW : Rd_entry_d zero seqW ownersW) (rootM : Rd_entry_d one seqM ownersPhi)
    (cutW : Je_seq_passive_cut_d seqW α passive)
    (cutM : Je_seq_passive_cut_d seqM α passive)
    (coverage : ∀ i l, Steel_indexed_application_d ω modelsW movesW ownersW chosenW i l →
      ∃ s j m, Js_cover_synchronous_heads_d H s i j ∧ Rd_entry_d s m J ∧
        (m = l ∨ M.mem m l))
    (firstOwners : ∀ s l A B, M.mem s β → Rd_entry_d s l J →
      (∀ q k, M.mem q s → Rd_entry_d q k J → False) →
      Rd_entry_d zero A ownersW → Rd_entry_d one B ownersPhi →
      ∃ i j, Js_cover_synchronous_heads_d H s i j ∧
        Rd_entry_d i A ownersW ∧ Rd_entry_d j B ownersPhi)
    (readDisagreement : ∀ s i j l A B, Js_cover_synchronous_heads_d H s i j →
      Rd_entry_d s l J → Rd_entry_d i A ownersW → Rd_entry_d j B ownersPhi →
      Js_cover_sequence_disagree_d A B l) :
    ∀ i l, Steel_indexed_application_d ω modelsW movesW ownersW chosenW i l →
      α = l ∨ M.mem α l := by
  intro i l application
  have ol : M.IsOrdinal l := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ordinal, _⟩ := application
    exact ordinal
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oα ol with same | above | short
  · exact Or.inl same
  · exact Or.inr above
  · obtain_dep ⟨s, j, m, head, selected, selectionLe⟩ := coverage i l application
    have selectedShort : M.mem m α := selectionLe.elim (fun eq => eq.symm ▸ short)
      (oα.transitive l short m)
    have sβ : M.mem s β := by
      obtain_dep ⟨p, row, _⟩ := head
      exact (clock.heads.2.2 s).mpr ⟨p, row⟩
    obtainₛ D, stage := ⟪q ∈ β | ∃ k, Rd_entry_d(q, k, J)⟫ via Z
    have sD : M.mem s D := (stage s).mpr ⟨sβ, m, selected⟩
    obtain_dep ⟨s₀, first, least⟩ := clock.heads.1.least_eq_l Z.1
      (fun q hq => ((stage q).mp hq).1) ⟨s, sD⟩
    obtain_dep ⟨s₀β, l₀, firstIndex⟩ := (stage s₀).mp first
    have noEarlier (q k : M.Domain) (before : M.mem q s₀) (index : Rd_entry_d q k J) :
        False := by
      have qβ := clock.heads.1.transitive s₀ s₀β q before
      rcases least q ((stage q).mpr ⟨qβ, k, index⟩) with same | later
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) q (same ▸ before)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) s₀ ((clock.heads.1.mem s₀β).transitive q before s₀ later)
    have firstShort : M.mem l₀ α := by
      rcases least s sD with same | earlier
      · have equalIndex := clock.indices.2 s l₀ m (same ▸ firstIndex) selected
        exact equalIndex.symm ▸ selectedShort
      · exact oα.transitive m selectedShort l₀
          (clock.increases s₀ s l₀ m earlier firstIndex selected)
    obtain_dep ⟨i₀, j₀, firstHead, ownerW, ownerM⟩ :=
      firstOwners s₀ l₀ seqW seqM s₀β firstIndex noEarlier rootW rootM
    obtain_dep ⟨r, κ, F, tag, differs⟩ :=
      readDisagreement s₀ i₀ j₀ l₀ seqW seqM firstHead firstIndex ownerW ownerM
    have low : Je_seq_index_below_d r α := ⟨l₀, firstShort, κ, F, tag⟩
    have agree : M.mem r seqW ↔ M.mem r seqM :=
      ⟨fun h => ((cutM r).mp ((cutW r).mpr ⟨h, low⟩)).1,
        fun h => ((cutW r).mp ((cutM r).mpr ⟨h, low⟩)).1⟩
    exact (differs.elim (fun h => h.2 (agree.mp h.1)) (fun h => h.2 (agree.mpr h.1))).elim

/-- Construct the fully elementary map into the phalanx comparison's last
    model and give a lower bound on the completed length of each original `W` payload.
    The source row is the original second root. The exchange row supplies
    fixation of the constructed map, and the synchronized comparison supplies
    the completed lengths and their relation to the applied payloads. -/
theoremₛ js_local_core_fixed_embedding_and_w_lengths_l
    {ω zero one βPhi T Q G E Applied Degrees N L D α t c X R
      β H J w βW orderW modelsW mapsW movesW ownersW chosenW ownersPhi seqW seqM passive : M.Domain}
    (tree : Js_phalanx_tables_d Z one βPhi T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s βPhi → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s βPhi → M.mem one s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ i a, Rd_entry_d i a Q → It_source_d Z ω a)
    (literal : ∀ i a, Rd_entry_d i a Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) a)
    (second : M.SuccessorOf one zero)
    (firstExchange : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (lastStage : M.SuccessorOf βPhi t)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D)
    (weaselTree : It_tree_core_d Z ω w βW orderW modelsW mapsW movesW)
    (indexed : Steel_indexed_moves_d Z ω modelsW movesW ownersW chosenW)
    (clock : Js_cover_disagreement_clock_d Z β H J)
    (rootW : Rd_entry_d zero seqW ownersW) (rootM : Rd_entry_d one seqM ownersPhi)
    (cutW : Je_seq_passive_cut_d seqW α passive)
    (cutM : Je_seq_passive_cut_d seqM α passive)
    (coverage : ∀ i l, Steel_indexed_application_d ω modelsW movesW ownersW chosenW i l →
      ∃ s j m, Js_cover_synchronous_heads_d H s i j ∧ Rd_entry_d s m J ∧
        (m = l ∨ M.mem m l))
    (firstOwners : ∀ s l A B, M.mem s β → Rd_entry_d s l J →
      (∀ q k, M.mem q s → Rd_entry_d q k J → False) →
      Rd_entry_d zero A ownersW → Rd_entry_d one B ownersPhi →
      ∃ i j, Js_cover_synchronous_heads_d H s i j ∧
        Rd_entry_d i A ownersW ∧ Rd_entry_d j B ownersPhi)
    (readDisagreement : ∀ s i j l A B, Js_cover_synchronous_heads_d H s i j →
      Rd_entry_d s l J → Rd_entry_d i A ownersW → Rd_entry_d j B ownersPhi →
      Js_cover_sequence_disagree_d A B l) :
    (∃ d Y S f, Rd_entry_d t d Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧
      It_map_d G one t f ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f ∧
      ∀ x, M.mem x α → Rd_entry_d x x f) ∧
    ∀ i p κ ν F, Rd_entry_d i p movesW → It_payload_d p κ ν F →
      ∃ l r full, Steel_indexed_application_d ω modelsW movesW ownersW chosenW i l ∧
        (α = l ∨ M.mem α l) ∧ Rd_entry_d i r chosenW ∧ Rd_triple_d r l κ full ∧
        (l = ν → α = ν ∨ M.mem α ν) ∧
        ((ν = l ∧ F = full) ∨ (M.mem ν l ∧ ∀ a U, Rd_entry_d a U F ↔
          (∃ n, M.mem n ω ∧ Fn0_d n ν a) ∧ Rd_entry_d a U full)) := by
  obtain_dep ⟨d, targetRow⟩ := (tree.model_domain t).mp lastStage.predecessor_mem
  obtain_dep ⟨Y, S, target, transitive⟩ := literal t d targetRow
  obtain_dep ⟨f, graph, elementary, _, fixed⟩ :=
    js_local_core_terminal_embedding_l Z tree maps steps limits sources literal
      second firstExchange exchange oα lastRootRow lastRoot low targetRow target onBranch noDrop
  refine ⟨⟨d, Y, S, f, targetRow, target, transitive, graph, elementary, fixed⟩, ?_⟩
  intro i p κ ν F move payload
  obtain_dep ⟨l, application⟩ := indexed.total i p κ ν F move payload
  have bound := js_local_core_original_w_indexed_length_ge_l Z oα clock
    rootW rootM cutW cutM coverage firstOwners readDisagreement i l application
  have indexedRow := application
  obtain_dep ⟨_, _, r, q, point, support, applied, full,
    _, _, selected, _, tag, operation, recorded, _, restriction⟩ := indexedRow
  have same := weaselTree.move_function.2 i q p operation move
  subst q
  obtain ⟨eqPoint, eqSupport, eqApplied⟩ := recorded.unique_l payload
  subst point support applied
  exact ⟨l, r, full, application, bound, selected, tag, fun eq => eq ▸ bound, restriction⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
