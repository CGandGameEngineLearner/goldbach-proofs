import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.TerminalComparison
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.SetTheory.Card.Aleph.Basic


/-!
# Actual terminal transport of an internal cardinal successor

This draft closes the gap left by round 109.  The candidate successor is not
compared with an externally supplied tail successor.  Instead, the actual
terminal elementary map sends the candidate successor certificate itself, and
the target certificate is read in the tail carrier by the same internal
cardinal-successor formula.

The terminal producer only fixes the ordinals strictly below the exchange cut.
Consequently the main theorem keeps `α' = π(α)` explicit and does not assert
`α' = α`.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The original internal successor certificate gives ordinality, strict
predecessor membership, and the actual absence of short bijections in the
original carrier. -/
theoremₛ js_internal_cardinal_successor_ordinal_bijection_l
    {X κ δ : M.Domain}
    (successor : Js_internal_cardinal_successor_d Z X κ δ) :
    M.IsOrdinal δ ∧ M.mem κ δ ∧
      ∀ a f, M.mem a δ → M.mem f X → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a δ := by
  obtain_dep ⟨trans, pairs, hκ, hδ, next⟩ := successor
  let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, hκ⟩⟩
  let N := rt_model_l X ne
  let J := rt_pair_l trans ne Z.1 pairs
  let b : N.Domain := ⟨δ, hδ⟩
  have card : N.IsCardinal J b := next.1
  have κδ : M.mem κ δ := next.2.1
  have oδ : M.IsOrdinal δ := (rt_ordinal_iff_l trans ne (ZF.modelsKP Z) b).mp card.1
  refine ⟨oδ, κδ, ?_⟩
  intro a f aδ fX bij
  let v : N.Domain := ⟨a, trans δ hδ a aδ⟩
  let g : N.Domain := ⟨f, fX⟩
  have read : N.IsSetBijectionFromTo J g v b ↔
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a δ :=
    rt_bijection_l trans ne Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs g v b
  exact card.2 v aδ ⟨g, read.mpr bij⟩

/-- Elementary transport of the unchanged internal successor definition.
The source certificate supplies its own transitive membership interpretation
and pair closure; the target interpretation is supplied by the actual tail
carrier. -/
theoremₛ js_internal_cardinal_successor_transport_l
    {ω c d X R Y S κ κ' δ δ' π : M.Domain}
    (hω : M.IsOmega ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (targetTrans : M.TransitiveSet Y)
    (targetPairs : ∀ a b, M.mem a Y → M.mem b Y →
      ∃ p, M.mem p Y ∧ Pair_d M p a b)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (criticalImage : Rd_entry_d κ κ' π)
    (deltaImage : Rd_entry_d δ δ' π)
    (original : Js_internal_cardinal_successor_d Z X κ δ) :
    Js_internal_cardinal_successor_d Z Y κ' δ' := by
  obtain_dep ⟨trans, pairs, hκ, hδ, next⟩ := original
  have hκ' : M.mem κ' Y := map.1.1.output_mem_of_pairMember criticalImage
  have hδ' : M.mem δ' Y := map.1.1.output_mem_of_pairMember deltaImage
  refine ⟨targetTrans, targetPairs, hκ', hδ', ?_⟩
  let ne : Nonempty {x // M.mem x X} := ⟨⟨κ, hκ⟩⟩
  let ne' : Nonempty {x // M.mem x Y} := ⟨⟨κ', hκ'⟩⟩
  let J := rt_pair_l trans ne Z.1 pairs
  let J' := rt_pair_l targetTrans ne' Z.1 targetPairs
  let ρ : Env (rt_model_l X ne) 2 :=
    ⟨Fin.cases ⟨δ, hδ⟩ (fun _ => ⟨κ, hκ⟩), fun _ => ⟨δ, hδ⟩⟩
  let η : Env (rt_model_l Y ne') 2 :=
    ⟨Fin.cases ⟨δ', hδ'⟩ (fun _ => ⟨κ', hκ'⟩), fun _ => ⟨δ', hδ'⟩⟩
  let φ : Formula 1 2 := Formula.isCardinalSuccessor kpair_convention_l .newest (.bound 1)
  have closed : φ.FreeClosed := Formula.isCardinalSuccessor_freeClosed _ _ _ rfl rfl
  obtainₛ zero, empty := ⟪∅[M]⟫
  have truth := spred_source_l (kp_pair_l (ZF.modelsKP Z)) Z hω
    ⟨c, R, d, S, source.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) empty, target.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) empty, map⟩
    ne ne' φ closed ρ η (Fin.cases deltaImage (fun _ => criticalImage))
  have sourceRead := Formula.satisfies_isCardinalSuccessor_iff J
    (rt_model_ext_l Z.1 trans ne) ρ .newest (.bound 1)
  have targetRead := Formula.satisfies_isCardinalSuccessor_iff J'
    (rt_model_ext_l Z.1 targetTrans ne') η .newest (.bound 1)
  exact targetRead.mp (truth.mp (sourceRead.mpr next))

/-- The actual terminal comparison sends the candidate internal successor of
`α` to an internal successor of `π(α)` in the tail.  No equality between the
source successor and any independently supplied target successor is assumed. -/
theoremₛ js_local_core_terminal_internal_successor_transport_l
    {ω zero one T Q G E A Degrees N L D α αSuccessor t c X R d Y S
      lh : M.Domain}
    (tree : Js_phalanx_tables_d Z one lh T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s lh → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s lh → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D)
    (successor : Js_internal_cardinal_successor_d Z X α αSuccessor) :
    ∃ π α' αSuccessor',
      It_map_d G one t π ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π ∧
      (∀ x, M.mem x α → Rd_entry_d x x π) ∧
      Rd_entry_d α α' π ∧ Rd_entry_d αSuccessor αSuccessor' π ∧
      Js_internal_cardinal_successor_d Z Y α' αSuccessor' := by
  obtain_dep ⟨π, lastMap, lastArrow, _clean, lastFixed⟩ :=
    js_local_core_terminal_embedding_l Z tree maps steps limits sources literal
      second first exchange oα lastRootRow lastRoot low targetRow target
      onBranch noDrop
  obtain_dep ⟨Y₀, S₀, _K, targetMem, targetSource⟩ :=
    (sources t d targetRow).mem_l Z (literal t d targetRow)
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) target.1 targetMem.1
  obtain_dep ⟨sourceTrans, sourcePair, hα, hαSuccessor, next⟩ := successor
  obtain_dep ⟨α', _α'Mem, alphaImage⟩ := lastArrow.1.1.2.2 α hα
  obtain_dep ⟨αSuccessor', _αSuccessor'Mem, successorImage⟩ :=
    lastArrow.1.1.2.2 αSuccessor hαSuccessor
  have transported : Js_internal_cardinal_successor_d Z Y α' αSuccessor' :=
    js_internal_cardinal_successor_transport_l Z maps.omega lastRoot target
      targetSource.transitive (targetSource.algebra_l (ZF.modelsKP Z)).pair lastArrow
      alphaImage successorImage ⟨sourceTrans, sourcePair, hα, hαSuccessor, next⟩
  exact ⟨π, α', αSuccessor', lastMap, lastArrow, lastFixed,
    alphaImage, successorImage, transported⟩

/-- A consumer of the terminal transport exposes the ordinal and bijection
semantics of the transported successor in the actual tail carrier. -/
theoremₛ js_local_core_terminal_internal_successor_semantics_l
    {ω zero one T Q G E A Degrees N L D α αSuccessor t c X R d Y S
      lh : M.Domain}
    (tree : Js_phalanx_tables_d Z one lh T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s lh → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s lh → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D)
    (successor : Js_internal_cardinal_successor_d Z X α αSuccessor) :
    ∃ π α' αSuccessor',
      It_map_d G one t π ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π ∧
      (∀ x, M.mem x α → Rd_entry_d x x π) ∧
      Rd_entry_d α α' π ∧ Rd_entry_d αSuccessor αSuccessor' π ∧
      Js_internal_cardinal_successor_d Z Y α' αSuccessor' ∧
      M.mem α' Y ∧ M.mem αSuccessor' Y ∧
      M.IsOrdinal αSuccessor' ∧ M.mem α' αSuccessor' ∧
      ∀ a f, M.mem a αSuccessor' → M.mem f Y →
        ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a αSuccessor' := by
  obtain_dep ⟨π, α', αSuccessor', lastMap, lastArrow, lastFixed,
      alphaImage, successorImage, transported⟩ :=
    js_local_core_terminal_internal_successor_transport_l Z tree maps steps limits
      sources literal second first exchange oα lastRootRow lastRoot low
      targetRow target onBranch noDrop successor
  obtain_dep ⟨ordinal, strict, noShort⟩ :=
    js_internal_cardinal_successor_ordinal_bijection_l Z transported
  have hα'Y : M.mem α' Y := lastArrow.1.1.output_mem_of_pairMember alphaImage
  have hαSuccessor'Y : M.mem αSuccessor' Y :=
    lastArrow.1.1.output_mem_of_pairMember successorImage
  exact ⟨π, α', αSuccessor', lastMap, lastArrow, lastFixed,
    alphaImage, successorImage, transported, hα'Y, hαSuccessor'Y,
    ordinal, strict, noShort⟩

/-- Consumer for the round-109 candidate bound.  The image of `β` is now below
the transported successor, which is an actual tail successor of `π(α)`.  Same
index identification is retained only in the genuinely fixed case `β < α`. -/
theoremₛ js_local_core_candidate_below_terminal_successor_l
    {ω zero one T Q G E A Degrees N L D α αSuccessor β t c X R d Y S
      lh : M.Domain}
    (tree : Js_phalanx_tables_d Z one lh T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s lh → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s lh → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D)
    (oβ : M.IsOrdinal β)
    (successor : Js_internal_cardinal_successor_d Z X α αSuccessor)
    (belowSuccessor : M.mem β αSuccessor) :
    ∃ π α' β' αSuccessor',
      It_map_d G one t π ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π ∧
      (∀ x, M.mem x α → Rd_entry_d x x π) ∧
      Rd_entry_d α α' π ∧ Rd_entry_d β β' π ∧
      Rd_entry_d αSuccessor αSuccessor' π ∧
      Js_internal_cardinal_successor_d Z Y α' αSuccessor' ∧
      M.mem β' αSuccessor' ∧
      ((M.mem β α ∧ β' = β) ∨ (α = β ∨ M.mem α β)) := by
  obtain_dep ⟨trans, pairs, hα, hαSuccessor, next⟩ := successor
  have hβ : M.mem β X := trans αSuccessor hαSuccessor β belowSuccessor
  obtain_dep ⟨π, α', αSuccessor', lastMap, lastArrow, lastFixed,
      alphaImage, successorImage, transported⟩ :=
    js_local_core_terminal_internal_successor_transport_l Z tree maps steps limits
      sources literal second first exchange oα lastRootRow lastRoot low
      targetRow target onBranch noDrop ⟨trans, pairs, hα, hαSuccessor, next⟩
  obtain_dep ⟨β', _β'Mem, betaImage⟩ := lastArrow.1.1.2.2 β hβ
  have transportedBound : M.mem β' αSuccessor' :=
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega lastRoot target lastArrow
      betaImage successorImage).mp belowSuccessor
  refine ⟨π, α', β', αSuccessor', lastMap, lastArrow, lastFixed,
    alphaImage, betaImage, successorImage, transported, transportedBound, ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oβ oα with same | below | above
  · exact Or.inr (Or.inl same.symm)
  · have fixedIndex := lastFixed β below
    have imageIndex : β' = β := lastArrow.1.1.1.2 β β' β betaImage fixedIndex
    exact Or.inl ⟨below, imageIndex⟩
  · exact Or.inr (Or.inr above)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
