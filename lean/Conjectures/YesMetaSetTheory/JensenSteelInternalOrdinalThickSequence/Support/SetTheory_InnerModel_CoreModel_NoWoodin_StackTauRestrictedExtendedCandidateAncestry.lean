import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedCertifiedCandidateExtension
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensation

/-! # 4.19: ancestry for candidates first registered after a real extension

The old candidate family is extended by local successor registrations.  Exact
row-table extension separates old rows from the one new successor row; the
limit case retains only old rows.  Old-family ancestry is lifted, fresh-row
ancestry is produced from the registration split, and old-family comparison
is extended through each new candidate's single old anchor.  No extended
ancestry or extended-family comparability is assumed.
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_stack_indexed_application_lower_l
    {ω Q E Owner rows Q' E' Owner' rows' stage index : M.Domain}
    (modelInto : ∀ {c}, Rd_entry_d stage c Q' → Rd_entry_d stage c Q)
    (moveInto : ∀ {p}, Rd_entry_d stage p E' → Rd_entry_d stage p E)
    (ownerInto : ∀ {a}, Rd_entry_d stage a Owner' → Rd_entry_d stage a Owner)
    (rowInto : ∀ {r}, Rd_entry_d stage r rows' → Rd_entry_d stage r rows)
    (application : Steel_indexed_application_d ω Q' E' Owner' rows' stage index) :
    Steel_indexed_application_d ω Q E Owner rows stage index := by
  obtain_dep ⟨c, A, r, p, κ, L, F, H, hc, hA, hr, rA, tag, hp, payload,
    ordinal, restriction⟩ := application
  exact ⟨c, A, r, p, κ, L, F, H, modelInto hc, ownerInto hA, rowInto hr,
    rA, tag, moveInto hp, payload, ordinal, restriction⟩

private theoremₛ js_stack_application_move_l
    {ω Q E Owner rows stage index : M.Domain}
    (application : Steel_indexed_application_d ω Q E Owner rows stage index) :
    ∃ p, Rd_entry_d stage p E := by
  obtain_dep ⟨_c, _A, _r, p, _κ, _L, _F, _H, _hc, _hA, _hr, _rA, _tag,
    hp, _payload, _ordinal, _restriction⟩ := application
  exact ⟨p, hp⟩

include Z in
private theoremₛ js_stack_application_stage_mem_l
    {ω root length order Q G E Owner rows stage index : M.Domain}
    (tree : It_tree_core_d Z ω root length order Q G E)
    (application : Steel_indexed_application_d ω Q E Owner rows stage index) :
    M.mem stage length := by
  obtain_dep ⟨p, moveEntry⟩ := js_stack_application_move_l application
  obtain_dep ⟨successorStage, successorMem, successor⟩ :=
    (tree.move_domain stage).mp ⟨p, moveEntry⟩
  exact tree.diagram.order.ordinal.transitive successorStage
    successorMem stage successor.predecessor_mem

theoremₛ js_stack_extended_comparison_symm_l
    {X η P A Y ζ Q B : M.Domain}
    (comparison : Js_stack_sequence_comparison_d X η P A Y ζ Q B) :
    Js_stack_sequence_comparison_d Y ζ Q B X η P A := by
  rcases comparison with same | below | above
  · exact Or.inl ⟨same.1.symm, same.2.1.symm, same.2.2.1.symm, same.2.2.2.symm⟩
  · exact Or.inr (Or.inr ⟨below.1, below.2.1, below.2.2.1, below.2.2.2⟩)
  · exact Or.inr (Or.inl ⟨above.1, above.2.1, above.2.2.1, above.2.2.2⟩)

theoremₛ js_stack_extended_passive_cut_compose_l
    {E F η ζ P : M.Domain}
    (below : M.MemberSubset η ζ)
    (low : Je_seq_passive_cut_d E η P)
    (high : Je_seq_passive_cut_d F ζ E) :
    Je_seq_passive_cut_d F η P := by
  intro p
  constructor
  · intro passive
    obtain_dep ⟨member, index, indexBelow, criticalPoint, extender, tag⟩ :=
      (low p).mp passive
    exact ⟨((high p).mp member).1, index, indexBelow, criticalPoint, extender, tag⟩
  · rintro ⟨member, index, indexBelow, criticalPoint, extender, tag⟩
    have middle := (high p).mpr
      ⟨member, index, below index indexBelow, criticalPoint, extender, tag⟩
    exact (low p).mpr ⟨middle, index, indexBelow, criticalPoint, extender, tag⟩

theoremₛ js_stack_extended_top_rows_compose_l
    {E F η ζ A : M.Domain}
    (below : M.mem η ζ)
    (top : Js_stack_top_rows_d E η A)
    (high : Je_seq_passive_cut_d F ζ E) :
    Js_stack_top_rows_d F η A := by
  intro p
  constructor
  · intro member
    obtain_dep ⟨middle, criticalPoint, extender, tag⟩ := (top p).mp member
    exact ⟨((high p).mp middle).1, criticalPoint, extender, tag⟩
  · rintro ⟨member, criticalPoint, extender, tag⟩
    have middle := (high p).mpr ⟨member, η, below, criticalPoint, extender, tag⟩
    exact (top p).mpr ⟨middle, criticalPoint, extender, tag⟩

include Z in
private theoremₛ js_stack_extended_level_under_passive_cut_l
    {G P a X η : M.Domain}
    (ordinal : M.IsOrdinal a) (level : Ja_value_d P a X)
    (height : Ra_height_d η X) (indexed : Je_seq_indexed_d G)
    (cut : Je_seq_passive_cut_d G η P) : Ja_value_d G a X := by
  have transitive := ja_value_trans_l (ZF.models_kpi_l Z) level
  apply ja_value_congr_l (ZF.models_kpi_l Z) ordinal level
  intro p member
  refine ⟨fun passive => ((cut p).mp passive).1, fun passive => ?_⟩
  obtain_dep ⟨index, criticalPoint, extender, indexOrdinal, tag⟩ := indexed p passive
  have indexMember : M.mem index X := by
    obtain_dep ⟨_pair, _tag, outer⟩ := tag
    exact (outer.mem_l M transitive member).1
  exact (cut p).mpr ⟨passive, index, (height index).mpr ⟨indexMember, indexOrdinal⟩,
    criticalPoint, extender, tag⟩

include Z in
private theoremₛ js_stack_extended_levels_on_sequence_compare_l
    {G a b X η P A Y ζ Q B : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (oη : M.IsOrdinal η) (oζ : M.IsOrdinal ζ)
    (lx : Ja_value_d G a X) (ly : Ja_value_d G b Y)
    (hx : Ra_height_d η X) (hy : Ra_height_d ζ Y)
    (px : Je_seq_passive_cut_d G η P) (py : Je_seq_passive_cut_d G ζ Q)
    (tx : Js_stack_top_rows_d G η A) (ty : Js_stack_top_rows_d G ζ B) :
    Js_stack_sequence_comparison_d X η P A Y ζ Q B := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa ob with eq | ab | ba
  · subst b
    have carriers := ja_value_unique_l (ZF.models_kpi_l Z) lx ly
    subst Y
    have heights := Z.1.eq_of_same_members η ζ fun i => (hx i).trans (hy i).symm
    subst ζ
    exact Or.inl ⟨rfl, rfl,
      Z.1.eq_of_same_members P Q (fun p => (px p).trans (py p).symm),
      Z.1.eq_of_same_members A B (fun p => (tx p).trans (ty p).symm)⟩
  · have carrierMem := ja_value_mem_l (ZF.models_kpi_l Z) ab lx ly
    obtain_dep ⟨ordinalPart, partMem, readPart⟩ := ja_ordinal_part_l Z ob ly carrierMem
    have heightEq := Z.1.eq_of_same_members ordinalPart η fun i =>
      (readPart i).trans (hx i).symm
    have heightMem : M.mem η ζ := (hy η).mpr ⟨heightEq ▸ partMem, oη⟩
    exact Or.inr (Or.inl ⟨carrierMem, heightMem,
      js_stack_passive_cut_nested_l (oζ.transitive η heightMem) px py,
      js_stack_top_rows_of_passive_cut_l heightMem tx py⟩)
  · have carrierMem := ja_value_mem_l (ZF.models_kpi_l Z) ba ly lx
    obtain_dep ⟨ordinalPart, partMem, readPart⟩ := ja_ordinal_part_l Z oa lx carrierMem
    have heightEq := Z.1.eq_of_same_members ordinalPart ζ fun i =>
      (readPart i).trans (hy i).symm
    have heightMem : M.mem ζ η := (hx ζ).mpr ⟨heightEq ▸ partMem, oζ⟩
    exact Or.inr (Or.inr ⟨carrierMem, heightMem,
      js_stack_passive_cut_nested_l (oη.transitive ζ heightMem) py px,
      js_stack_top_rows_of_passive_cut_l heightMem ty px⟩)

/-- Local evidence for a candidate first registered at the new successor stage.
The anchor is one old candidate, not a consistency assumption for the extended
family.  Its indexed passive sequence supplies the common sequence used below
to derive every old/new and new/new comparison. -/
structure Js_stack_new_candidate_registration_d
    (oldLength newRow oldRows oldCandidates newCandidates candidateCode carrier height passive top
      anchorCode anchorCarrier anchorHeight anchorPassive anchorTop : M.Domain)
    (candidateBound : M.Domain) : Prop where
  member : M.mem candidateCode newCandidates
  fresh : ¬ M.mem candidateCode oldCandidates
  bound : M.mem candidateCode candidateBound
  data : Rd_quad_d candidateCode carrier height passive top
  anchor_member : M.mem anchorCode oldCandidates
  anchor_data : Rd_quad_d anchorCode anchorCarrier anchorHeight anchorPassive anchorTop
  carrier_below : M.mem carrier anchorCarrier
  height_below : M.mem height anchorHeight
  anchor_indexed : Je_seq_indexed_d anchorPassive
  passive_cut : Je_seq_passive_cut_d anchorPassive height passive
  top_rows : Js_stack_top_rows_d anchorPassive height top
  layer : Ra_level_d passive carrier
  height_native : Ra_height_d height carrier
  height_ordinal : M.IsOrdinal height
  passive_split : ∀ row, M.mem row passive →
    row = newRow ∨ ∃ stage, M.mem stage oldLength ∧ Rd_entry_d stage row oldRows

/-- Exact row-table extension at a real new successor stage, or the old-row-only
limit case.  The original Round 110 definition is left unchanged; in particular
this type does not impose the impossible `newStage < oldLength` condition. -/
inductive Js_stack_certified_candidate_extension_d
    (Z : M.Models ZF)
    (ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates newRow newIndex newPoint newExtender : M.Domain) : Prop where
  | successor
      {predecessor : M.Domain}
      (step : It_extension_d oldLength oldLength predecessor oldOrder oldModels oldMaps
        oldMoves newLength newOrder newModels newMaps newMoves)
      (ownerRows : ∀ i a, Rd_entry_d i a newOwners ↔ Rd_entry_d i a oldOwners)
      (rows : ∀ i r, Rd_entry_d i r newRows ↔
        Rd_entry_d i r oldRows ∨ i = oldLength ∧ r = newRow)
      (formed : ∃ c X η P A, M.mem c newCandidates ∧ ¬ M.mem c oldCandidates ∧
        Rd_quad_d c X η P A ∧ M.mem newRow P ∧ M.mem newIndex η)
      (application : Steel_indexed_application_d ω newModels newMoves newOwners
        newRows oldLength newIndex)
      (rowTag : Rd_triple_d newRow newIndex newPoint newExtender) :
      Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder oldModels
        oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps newMoves
        newOwners newRows oldCandidates newCandidates newRow newIndex newPoint newExtender
  | limit
      {branch : M.Domain}
      (step : It_limit_extension_d Z ω root oldLength oldOrder oldModels oldMaps oldMoves
        branch newLength newOrder newModels newMaps)
      (moveEq : oldMoves = newMoves)
      (oldLimit : M.IsLimitOrdinal oldLength)
      (ownerRows : ∀ i a, Rd_entry_d i a newOwners ↔ Rd_entry_d i a oldOwners)
      (rows : ∀ i r, Rd_entry_d i r newRows ↔ Rd_entry_d i r oldRows)
      (familyOld : ∀ c, M.mem c newCandidates → M.mem c oldCandidates) :
      Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder oldModels
        oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps newMoves
        newOwners newRows oldCandidates newCandidates newRow newIndex newPoint newExtender

include Z in
theoremₛ Js_stack_certified_candidate_extension_d.length_mem_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates newRow newIndex newPoint newExtender : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps
      newMoves newOwners newRows oldCandidates newCandidates newRow newIndex newPoint
      newExtender) : M.mem oldLength newLength := by
  cases extension with
  | successor step _ _ _ _ _ => exact step.1.predecessor_mem
  | limit step _ _ _ _ _ => exact step.successor.predecessor_mem

include Z in
theoremₛ Js_stack_certified_candidate_extension_d.new_length_ordinal_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates newRow newIndex newPoint newExtender : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps
      newMoves newOwners newRows oldCandidates newCandidates newRow newIndex newPoint
      newExtender)
    (oldOrdinal : M.IsOrdinal oldLength) : M.IsOrdinal newLength := by
  cases extension with
  | successor step _ _ _ _ _ =>
      exact KP.successor_isOrdinal (ZF.modelsKP Z) oldOrdinal step.1
  | limit step _ _ _ _ _ =>
      exact KP.successor_isOrdinal (ZF.modelsKP Z) oldOrdinal step.successor

include Z in
theoremₛ Js_stack_certified_candidate_extension_d.row_into_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates newRow newIndex newPoint newExtender : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps
      newMoves newOwners newRows oldCandidates newCandidates newRow newIndex newPoint
      newExtender)
    {i r : M.Domain} (entry : Rd_entry_d i r oldRows) : Rd_entry_d i r newRows := by
  cases extension with
  | successor _ _ rows _ _ _ => exact (rows i r).mpr (Or.inl entry)
  | limit _ _ _ _ rows _ => exact (rows i r).mpr entry

include Z in
theoremₛ Js_stack_certified_candidate_extension_d.old_application_lift_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates newRow newIndex newPoint newExtender : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps
      newMoves newOwners newRows oldCandidates newCandidates newRow newIndex newPoint
      newExtender)
    {stage index : M.Domain}
    (application : Steel_indexed_application_d ω oldModels oldMoves oldOwners
      oldRows stage index) :
    Steel_indexed_application_d ω newModels newMoves newOwners newRows stage index := by
  cases extension with
  | successor step ownerRows rows _ _ _ =>
      exact js_stack_indexed_application_lift_l
        (fun {i c} entry => step.2.2.1 i c entry)
        (fun {i p} entry => step.2.2.2.2.1 i p entry)
        (fun {i a} entry => (ownerRows i a).mpr entry)
        (fun {i r} entry => (rows i r).mpr (Or.inl entry)) application
  | limit step moveEq _ ownerRows rows _ =>
      obtain_dep ⟨L, A, p, H, R, r, d, N, W, P, _order, _system, _limit, _mem,
        _transitive, _cone, modelRead, _mapRead⟩ := step.limit
      exact js_stack_indexed_application_lift_l
        (fun {stage model} entry => (modelRead stage model).mpr (Or.inl entry))
        (fun {stage operation} entry => moveEq ▸ entry)
        (fun {i a} entry => (ownerRows i a).mpr entry)
        (fun {i r} entry => (rows i r).mpr entry) application

include Z in
theoremₛ Js_stack_certified_candidate_extension_d.new_application_old_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates newRow newIndex newPoint newExtender : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps
      newMoves newOwners newRows oldCandidates newCandidates newRow newIndex newPoint
      newExtender)
    (oldTree : It_tree_core_d Z ω root oldLength oldOrder oldModels oldMaps oldMoves)
    (newTree : It_tree_core_d Z ω root newLength newOrder newModels newMaps newMoves)
    {stage index : M.Domain} (stageOld : M.mem stage oldLength)
    (application : Steel_indexed_application_d ω newModels newMoves newOwners
      newRows stage index) :
    Steel_indexed_application_d ω oldModels oldMoves oldOwners oldRows stage index := by
  have stageNe : stage ≠ oldLength :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) oldLength (eq ▸ stageOld)
  cases extension with
  | successor step ownerRows rows _ _ _ =>
      have modelInto : ∀ {c}, Rd_entry_d stage c newModels →
          Rd_entry_d stage c oldModels := by
        intro c entry
        obtain_dep ⟨oldCode, oldEntry⟩ :=
          (oldTree.diagram.model_domain stage).mp stageOld
        have oldEntryNew : Rd_entry_d stage oldCode newModels :=
          step.2.2.1 stage oldCode oldEntry
        have sameCode : oldCode = c :=
          newTree.diagram.model_function.2 stage oldCode c oldEntryNew entry
        exact sameCode ▸ oldEntry
      exact js_stack_indexed_application_lower_l
        modelInto
        (fun {p} entry => (step.2.2.2.2.2 stage p stageNe).mp entry)
        (fun {a} entry => (ownerRows stage a).mp entry)
        (fun {r} entry => ((rows stage r).mp entry).elim id
          (fun fresh => (stageNe fresh.1).elim)) application
  | limit step moveEq _ ownerRows rows _ =>
      obtain_dep ⟨L, A, p, H, R, r, d, N, W, P, _order, _system, _limit, _mem,
        _transitive, _cone, modelRead, _mapRead⟩ := step.limit
      exact js_stack_indexed_application_lower_l
        (fun {c} entry => ((modelRead stage c).mp entry).elim id
          (fun fresh => (stageNe fresh.1).elim))
        (fun {p} entry => moveEq.symm ▸ entry)
        (fun {a} entry => (ownerRows stage a).mp entry)
        (fun {r} entry => (rows stage r).mp entry) application

include Z in
theoremₛ js_stack_new_candidate_compare_old_l
    {oldLength newRow oldRows oldCandidates newCandidates candidateCode carrier height passive top
      anchorCode anchorCarrier anchorHeight anchorPassive anchorTop
      oldCode oldCarrier oldHeight oldPassive oldTop candidateBound : M.Domain}
    (registration : Js_stack_new_candidate_registration_d oldLength newRow oldRows oldCandidates
      newCandidates candidateCode carrier height passive top anchorCode anchorCarrier
      anchorHeight anchorPassive anchorTop candidateBound)
    (oldOrdinal : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      M.IsOrdinal η)
    (oldLayers : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (oldComparable : ∀ {r s X η P A Y ζ Q B}, M.mem r oldCandidates →
      M.mem s oldCandidates → Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (oldMember : M.mem oldCode oldCandidates)
    (oldData : Rd_quad_d oldCode oldCarrier oldHeight oldPassive oldTop) :
    Js_stack_sequence_comparison_d carrier height passive top oldCarrier oldHeight
      oldPassive oldTop := by
  rcases oldComparable oldMember registration.anchor_member oldData registration.anchor_data with
    same | below | above
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := same
    exact Or.inr (Or.inl ⟨registration.carrier_below, registration.height_below,
      registration.passive_cut, registration.top_rows⟩)
  · obtain_dep ⟨newIndex, newIndexOrdinal, newLevel⟩ := registration.layer
    obtain_dep ⟨oldIndex, oldIndexOrdinal, oldLevel⟩ := (oldLayers oldMember oldData).1
    have newLevel' := js_stack_extended_level_under_passive_cut_l Z newIndexOrdinal newLevel
      registration.height_native registration.anchor_indexed registration.passive_cut
    have oldLevel' := js_stack_extended_level_under_passive_cut_l Z oldIndexOrdinal oldLevel
      (oldLayers oldMember oldData).2 registration.anchor_indexed below.2.2.1
    exact js_stack_extended_levels_on_sequence_compare_l Z newIndexOrdinal oldIndexOrdinal
      registration.height_ordinal (oldOrdinal oldMember oldData) newLevel' oldLevel'
      registration.height_native (oldLayers oldMember oldData).2 registration.passive_cut
      below.2.2.1 registration.top_rows below.2.2.2
  · obtain_dep ⟨oldIndex, oldIndexOrdinal, oldLevel⟩ := (oldLayers oldMember oldData).1
    have transitive := ja_value_trans_l (ZF.models_kpi_l Z) oldLevel
    exact Or.inr (Or.inl ⟨transitive anchorCarrier above.1 carrier registration.carrier_below,
      (oldOrdinal oldMember oldData).transitive anchorHeight above.2.1 height
        registration.height_below,
      js_stack_extended_passive_cut_compose_l
        (((oldOrdinal oldMember oldData).mem above.2.1).transitive height registration.height_below)
        registration.passive_cut above.2.2.1,
      js_stack_extended_top_rows_compose_l registration.height_below
        registration.top_rows above.2.2.1⟩)

include Z in
theoremₛ js_stack_new_candidate_compare_new_l
    {oldLength newRow oldRows oldCandidates newCandidates
      candidateBound
      firstCode firstCarrier firstHeight firstPassive firstTop
      firstAnchor firstAnchorCarrier firstAnchorHeight firstAnchorPassive firstAnchorTop
      secondCode secondCarrier secondHeight secondPassive secondTop
      secondAnchor secondAnchorCarrier secondAnchorHeight secondAnchorPassive secondAnchorTop
      : M.Domain}
    (first : Js_stack_new_candidate_registration_d oldLength newRow oldRows oldCandidates
      newCandidates firstCode firstCarrier firstHeight firstPassive firstTop firstAnchor
      firstAnchorCarrier firstAnchorHeight firstAnchorPassive firstAnchorTop candidateBound)
    (second : Js_stack_new_candidate_registration_d oldLength newRow oldRows oldCandidates
      newCandidates secondCode secondCarrier secondHeight secondPassive secondTop secondAnchor
      secondAnchorCarrier secondAnchorHeight secondAnchorPassive secondAnchorTop candidateBound)
    (oldOrdinal : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      M.IsOrdinal η)
    (oldLayers : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (oldComparable : ∀ {r s X η P A Y ζ Q B}, M.mem r oldCandidates →
      M.mem s oldCandidates → Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B) :
    Js_stack_sequence_comparison_d firstCarrier firstHeight firstPassive firstTop
      secondCarrier secondHeight secondPassive secondTop := by
  have toSecondAnchor := js_stack_new_candidate_compare_old_l Z first oldOrdinal oldLayers
    oldComparable second.anchor_member second.anchor_data
  rcases toSecondAnchor with same | below | above
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := same
    exact Or.inr (Or.inr ⟨second.carrier_below, second.height_below,
      second.passive_cut, second.top_rows⟩)
  · obtain_dep ⟨firstIndex, firstIndexOrdinal, firstLevel⟩ := first.layer
    obtain_dep ⟨secondIndex, secondIndexOrdinal, secondLevel⟩ := second.layer
    have firstLevel' := js_stack_extended_level_under_passive_cut_l Z firstIndexOrdinal
      firstLevel first.height_native second.anchor_indexed below.2.2.1
    have secondLevel' := js_stack_extended_level_under_passive_cut_l Z secondIndexOrdinal
      secondLevel second.height_native second.anchor_indexed second.passive_cut
    exact js_stack_extended_levels_on_sequence_compare_l Z firstIndexOrdinal secondIndexOrdinal
      first.height_ordinal second.height_ordinal firstLevel' secondLevel'
      first.height_native second.height_native below.2.2.1 second.passive_cut
      below.2.2.2 second.top_rows
  · obtain_dep ⟨firstIndex, firstIndexOrdinal, firstLevel⟩ := first.layer
    have transitive := ja_value_trans_l (ZF.models_kpi_l Z) firstLevel
    exact Or.inr (Or.inr ⟨transitive secondAnchorCarrier above.1 secondCarrier second.carrier_below,
      first.height_ordinal.transitive secondAnchorHeight above.2.1 secondHeight
        second.height_below,
      js_stack_extended_passive_cut_compose_l
        ((first.height_ordinal.mem above.2.1).transitive secondHeight second.height_below) second.passive_cut
        above.2.2.1,
      js_stack_extended_top_rows_compose_l second.height_below second.top_rows
        above.2.2.1⟩)

include Z in
theoremₛ js_stack_certified_candidate_extension_ancestry_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates candidateBound newRow newIndex newPoint newExtender : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps
      newMoves newOwners newRows oldCandidates newCandidates newRow newIndex newPoint newExtender)
    (oldOrdinal : M.IsOrdinal oldLength)
    (oldTree : It_tree_core_d Z ω root oldLength oldOrder oldModels oldMaps oldMoves)
    (newTree : It_tree_core_d Z ω root newLength newOrder newModels newMaps newMoves)
    (oldMovesTable : Steel_indexed_moves_d Z ω oldModels oldMoves oldOwners oldRows)
    (oldRowDomain : ∀ {stage row}, Rd_entry_d stage row oldRows → M.mem stage oldLength)
    (oldActivePayload : ∀ stage row, Rd_entry_d stage row oldRows →
      ∃ p κ L F, Rd_entry_d stage p oldMoves ∧ It_payload_d p κ L F)
    (oldSubset : M.MemberSubset oldCandidates newCandidates)
    (oldAncestry : Js_stack_candidate_row_ancestry_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows oldCandidates)
    (newRegistration : ∀ {c X η P A}, M.mem c newCandidates → ¬ M.mem c oldCandidates →
      Rd_quad_d c X η P A → ∃ anchorCode anchorCarrier anchorHeight anchorPassive anchorTop,
        Js_stack_new_candidate_registration_d oldLength newRow oldRows oldCandidates newCandidates
          c X η P A anchorCode anchorCarrier anchorHeight anchorPassive anchorTop candidateBound) :
    Js_stack_candidate_row_ancestry_d Z ω root newLength newOrder newModels newMaps
      newMoves newOwners newRows newCandidates := by
  have newOrdinal :=
    Js_stack_certified_candidate_extension_d.new_length_ordinal_l Z extension oldOrdinal
  have lengthMem := Js_stack_certified_candidate_extension_d.length_mem_l Z extension
  constructor
  · intro stage index rowCode _stageMem application rowEntry
    cases extension with
    | successor step ownerRows rows formed newApplication newTag =>
        rcases (step.1 stage).mp
          (js_stack_application_stage_mem_l Z newTree application) with stageOld | sameStage
        · have oldApplication :=
            Js_stack_certified_candidate_extension_d.new_application_old_l Z
              (.successor step ownerRows rows formed newApplication newTag) oldTree newTree
              stageOld application
          have oldRow : Rd_entry_d stage rowCode oldRows :=
            ((rows stage rowCode).mp rowEntry).elim id
              (fun fresh => (KP.mem_irrefl_d (ZF.modelsKP Z) oldLength
                (fresh.1 ▸ stageOld)).elim)
          obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
            candidateData, rowPassive⟩ := oldAncestry.1 stageOld oldApplication oldRow
          exact ⟨candidateCode, carrier, height, passive, top,
            oldSubset candidateCode candidateMember, candidateData, rowPassive⟩
        · have stageEq : stage = oldLength :=
            Z.1.eq_of_same_members stage oldLength sameStage
          subst stage
          have rowEq : rowCode = newRow := by
            rcases (rows oldLength rowCode).mp rowEntry with oldRow | fresh
            · exact (KP.mem_irrefl_d (ZF.modelsKP Z) oldLength
                (oldRowDomain oldRow)).elim
            · exact fresh.2
          subst rowCode
          obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
            _fresh, candidateData, rowPassive, _indexBelow⟩ := formed
          exact ⟨candidateCode, carrier, height, passive, top,
            candidateMember, candidateData, rowPassive⟩
    | limit step moveEq oldLimit ownerRows rows familyOld =>
        have stageOld : M.mem stage oldLength := by
          rcases (step.successor stage).mp
            (js_stack_application_stage_mem_l Z newTree application) with old | sameStage
          · exact old
          · have stageEq : stage = oldLength :=
              Z.1.eq_of_same_members stage oldLength sameStage
            subst stage
            obtain_dep ⟨p, moveEntry⟩ := js_stack_application_move_l application
            have oldMove : Rd_entry_d oldLength p oldMoves := moveEq.symm ▸ moveEntry
            obtain_dep ⟨earlier, earlierMem, successor⟩ :=
              (oldTree.move_domain oldLength).mp ⟨p, oldMove⟩
            have selfMem : M.mem oldLength oldLength :=
              oldLimit.1.transitive earlier earlierMem oldLength
                successor.predecessor_mem
            exact (KP.mem_irrefl_d (ZF.modelsKP Z) oldLength selfMem).elim
        have oldApplication :=
          Js_stack_certified_candidate_extension_d.new_application_old_l Z
            (newRow := newRow) (newIndex := newIndex) (newPoint := newPoint) (newExtender := newExtender)
            (.limit step moveEq oldLimit ownerRows rows familyOld) oldTree newTree
            stageOld application
        have oldRow : Rd_entry_d stage rowCode oldRows := (rows stage rowCode).mp rowEntry
        obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
          candidateData, rowPassive⟩ := oldAncestry.1 stageOld oldApplication oldRow
        exact ⟨candidateCode, carrier, height, passive, top,
          oldSubset candidateCode candidateMember,
          candidateData, rowPassive⟩
  · intro candidateCode carrier height passive top rowCode candidateMember candidateData rowPassive
    by_cases oldMember : M.mem candidateCode oldCandidates
    · obtain_dep ⟨stage, index, stageOld, rowEntry, application⟩ :=
        oldAncestry.2 oldMember candidateData rowPassive
      exact ⟨stage, index, newOrdinal.transitive oldLength lengthMem stage stageOld,
        Js_stack_certified_candidate_extension_d.row_into_l Z extension rowEntry,
        Js_stack_certified_candidate_extension_d.old_application_lift_l Z extension application⟩
    · obtain_dep ⟨anchorCode, anchorCarrier, anchorHeight, anchorPassive, anchorTop,
        registration⟩ := newRegistration candidateMember oldMember candidateData
      rcases registration.passive_split rowCode rowPassive with sameRow | oldRow
      · subst rowCode
        cases extension with
        | successor _ _ rows _ newApplication _ =>
            exact ⟨oldLength, newIndex, lengthMem,
              (rows oldLength newRow).mpr (Or.inr ⟨rfl, rfl⟩),
              newApplication⟩
        | limit _ _ _ _ _ familyOld =>
            exact (oldMember (familyOld candidateCode candidateMember)).elim
      · obtain_dep ⟨stage, stageOld, rowEntry⟩ := oldRow
        obtain_dep ⟨p, criticalPoint, payloadLength, extender, moveEntry, payload⟩ :=
          oldActivePayload stage rowCode rowEntry
        obtain_dep ⟨index, application⟩ := oldMovesTable.total stage p criticalPoint payloadLength
          extender moveEntry payload
        exact ⟨stage, index, newOrdinal.transitive oldLength lengthMem stage stageOld,
          Js_stack_certified_candidate_extension_d.row_into_l Z extension rowEntry,
          Js_stack_certified_candidate_extension_d.old_application_lift_l Z extension application⟩

include Z in
theoremₛ js_stack_certified_candidate_extension_family_properties_l
    {oldLength newRow oldRows candidateBound oldCandidates newCandidates : M.Domain}
    (oldSubset : M.MemberSubset oldCandidates newCandidates)
    (oldBound : M.MemberSubset oldCandidates candidateBound)
    (oldOrdinal : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      M.IsOrdinal η)
    (oldHigher : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s oldCandidates ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (oldLayers : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (oldComparable : ∀ {r s X η P A Y ζ Q B}, M.mem r oldCandidates →
      M.mem s oldCandidates → Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (newRowTotal : ∀ c, M.mem c newCandidates →
      ∃ X η P A, Rd_quad_d c X η P A)
    (newRegistration : ∀ {c X η P A}, M.mem c newCandidates → ¬ M.mem c oldCandidates →
      Rd_quad_d c X η P A → ∃ anchorCode anchorCarrier anchorHeight anchorPassive anchorTop,
        Js_stack_new_candidate_registration_d oldLength newRow oldRows oldCandidates newCandidates
          c X η P A anchorCode anchorCarrier anchorHeight anchorPassive anchorTop candidateBound) :
    (∀ {r X η P A}, M.mem r newCandidates → Rd_quad_d r X η P A → M.IsOrdinal η) ∧
    (∀ {r X η P A}, M.mem r newCandidates → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s newCandidates ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ) ∧
    (∀ {r s X η P A Y ζ Q B}, M.mem r newCandidates → M.mem s newCandidates →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B) ∧
    M.MemberSubset newCandidates candidateBound := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r X η P A member data
    by_cases oldMember : M.mem r oldCandidates
    · exact oldOrdinal oldMember data
    · obtain_dep ⟨anchorCode, anchorCarrier, anchorHeight, anchorPassive, anchorTop,
        registration⟩ := newRegistration member oldMember data
      exact registration.height_ordinal
  · intro r X η P A member data
    by_cases oldMember : M.mem r oldCandidates
    · obtain_dep ⟨s, Y, ζ, Q, B, higherMember, higherData, below⟩ := oldHigher oldMember data
      exact ⟨s, Y, ζ, Q, B, oldSubset s higherMember, higherData, below⟩
    · obtain_dep ⟨anchorCode, anchorCarrier, anchorHeight, anchorPassive, anchorTop,
        registration⟩ := newRegistration member oldMember data
      exact ⟨anchorCode, anchorCarrier, anchorHeight, anchorPassive, anchorTop,
        oldSubset anchorCode registration.anchor_member, registration.anchor_data,
        registration.height_below⟩
  · intro r s X η P A Y ζ Q B memberR memberS dataR dataS
    by_cases oldR : M.mem r oldCandidates
    · by_cases oldS : M.mem s oldCandidates
      · exact oldComparable oldR oldS dataR dataS
      · obtain_dep ⟨anchorCode, anchorCarrier, anchorHeight, anchorPassive, anchorTop,
          registration⟩ := newRegistration memberS oldS dataS
        exact js_stack_extended_comparison_symm_l
          (js_stack_new_candidate_compare_old_l Z registration oldOrdinal oldLayers
            oldComparable oldR dataR)
    · obtain_dep ⟨firstAnchor, firstAnchorCarrier, firstAnchorHeight, firstAnchorPassive,
        firstAnchorTop, firstRegistration⟩ := newRegistration memberR oldR dataR
      by_cases oldS : M.mem s oldCandidates
      · exact js_stack_new_candidate_compare_old_l Z firstRegistration oldOrdinal oldLayers
          oldComparable oldS dataS
      · obtain_dep ⟨secondAnchor, secondAnchorCarrier, secondAnchorHeight, secondAnchorPassive,
          secondAnchorTop, secondRegistration⟩ := newRegistration memberS oldS dataS
        exact js_stack_new_candidate_compare_new_l Z firstRegistration secondRegistration
          oldOrdinal oldLayers oldComparable
  · intro candidateCode member
    by_cases oldMember : M.mem candidateCode oldCandidates
    · exact oldBound candidateCode oldMember
    · obtain_dep ⟨X, η, P, A, data⟩ := newRowTotal candidateCode member
      obtain_dep ⟨anchorCode, anchorCarrier, anchorHeight, anchorPassive, anchorTop,
          registration⟩ := newRegistration member oldMember data
      exact registration.bound

include Z in
theoremₛ js_stack_certified_candidate_extension_construction_rows_limit_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates candidateBound newRow newIndex newPoint newExtender constructionRows
      : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps
      newMoves newOwners newRows oldCandidates newCandidates newRow newIndex newPoint newExtender)
    (oldOrdinal : M.IsOrdinal oldLength)
    (oldTree : It_tree_core_d Z ω root oldLength oldOrder oldModels oldMaps oldMoves)
    (newTree : It_tree_core_d Z ω root newLength newOrder newModels newMaps newMoves)
    (oldMovesTable : Steel_indexed_moves_d Z ω oldModels oldMoves oldOwners oldRows)
    (oldRowDomain : ∀ {stage row}, Rd_entry_d stage row oldRows → M.mem stage oldLength)
    (oldActivePayload : ∀ stage row, Rd_entry_d stage row oldRows →
      ∃ p κ L F, Rd_entry_d stage p oldMoves ∧ It_payload_d p κ L F)
    (oldSubset : M.MemberSubset oldCandidates newCandidates)
    (oldBound : M.MemberSubset oldCandidates candidateBound)
    (oldAncestry : Js_stack_candidate_row_ancestry_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows oldCandidates)
    (oldHigher : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s oldCandidates ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (oldLayers : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (oldComparable : ∀ {r s X η P A Y ζ Q B}, M.mem r oldCandidates →
      M.mem s oldCandidates → Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (newRowTotal : ∀ c, M.mem c newCandidates →
      ∃ X η P A, Rd_quad_d c X η P A)
    (newRegistration : ∀ {c X η P A}, M.mem c newCandidates → ¬ M.mem c oldCandidates →
      Rd_quad_d c X η P A → ∃ anchorCode anchorCarrier anchorHeight anchorPassive anchorTop,
        Js_stack_new_candidate_registration_d oldLength newRow oldRows oldCandidates newCandidates
          c X η P A anchorCode anchorCarrier anchorHeight anchorPassive anchorTop candidateBound)
    (readConstruction : ∀ r, M.mem r constructionRows ↔ ∃ stage index,
      M.mem stage newLength ∧ Rd_entry_d stage r newRows ∧
      Steel_indexed_application_d ω newModels newMoves newOwners newRows stage index) :
    ∃ stackRows,
      (∀ p, M.mem p stackRows ↔ ∃ r X η P A,
        M.mem r newCandidates ∧ Rd_quad_d r X η P A ∧ M.mem p P) ∧
      Je_seq_indexed_d stackRows ∧
      (∀ {r X η P A}, M.mem r newCandidates → Rd_quad_d r X η P A →
        Je_seq_passive_cut_d stackRows η P ∧ Js_stack_top_rows_d stackRows η A) ∧
      (∀ p, M.mem p constructionRows ↔ M.mem p stackRows) ∧
      M.MemberSubset newCandidates candidateBound := by
  have ancestry := js_stack_certified_candidate_extension_ancestry_l Z extension oldOrdinal
    oldTree newTree oldMovesTable oldRowDomain oldActivePayload oldSubset oldAncestry
    newRegistration
  have oldHeightOrdinal {r X η P A} (member : M.mem r oldCandidates)
      (data : Rd_quad_d r X η P A) : M.IsOrdinal η := by
    obtain_dep ⟨a, _, level⟩ := (oldLayers member data).1
    obtain_dep ⟨δ, ordinal, read⟩ := KP.ordinal_part_l (ZF.modelsKP Z) (ja_value_trans_l (ZF.models_kpi_l Z) level)
    have eq := Z.1.eq_of_same_members δ η fun x => (read x).trans ((oldLayers member data).2 x).symm
    exact eq ▸ ordinal
  obtain_dep ⟨ordinal, higher, comparable, extendedBound⟩ :=
    js_stack_certified_candidate_extension_family_properties_l Z oldSubset
      oldBound oldHeightOrdinal oldHigher oldLayers oldComparable newRowTotal
      newRegistration
  obtain_dep ⟨stackRows, members, indexed, cuts, same⟩ :=
    js_stack_construction_rows_limit_union_l Z ordinal higher comparable ancestry
      readConstruction
  exact ⟨stackRows, members, indexed, cuts, same, extendedBound⟩

include Z in
theoremₛ js_stack_certified_candidate_extension_first_registration_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates candidateBound newRow newIndex newPoint newExtender
      candidateCode carrier height passive top : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels newMaps
      newMoves newOwners newRows oldCandidates newCandidates newRow newIndex newPoint newExtender)
    (oldOrdinal : M.IsOrdinal oldLength)
    (oldTree : It_tree_core_d Z ω root oldLength oldOrder oldModels oldMaps oldMoves)
    (newTree : It_tree_core_d Z ω root newLength newOrder newModels newMaps newMoves)
    (oldMovesTable : Steel_indexed_moves_d Z ω oldModels oldMoves oldOwners oldRows)
    (oldRowDomain : ∀ {stage row}, Rd_entry_d stage row oldRows → M.mem stage oldLength)
    (oldActivePayload : ∀ stage row, Rd_entry_d stage row oldRows →
      ∃ p κ L F, Rd_entry_d stage p oldMoves ∧ It_payload_d p κ L F)
    (oldSubset : M.MemberSubset oldCandidates newCandidates)
    (oldAncestry : Js_stack_candidate_row_ancestry_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows oldCandidates)
    (newRegistration : ∀ {c X η P A}, M.mem c newCandidates → ¬ M.mem c oldCandidates →
      Rd_quad_d c X η P A → ∃ anchorCode anchorCarrier anchorHeight anchorPassive anchorTop,
        Js_stack_new_candidate_registration_d oldLength newRow oldRows oldCandidates newCandidates
          c X η P A anchorCode anchorCarrier anchorHeight anchorPassive anchorTop candidateBound)
    (candidateMember : M.mem candidateCode newCandidates)
    (candidateData : Rd_quad_d candidateCode carrier height passive top) :
    ∃ Least,
      (∀ row stage, M.PairMember (kp_pair_l (ZF.modelsKP Z)) row stage Least ↔
        Js_stack_candidate_native_least_stage_d ω newModels newMoves newOwners newRows
          newLength passive row stage) ∧
      ∀ row, M.mem row passive → ∃ stage, M.PairMember (kp_pair_l (ZF.modelsKP Z)) row stage Least := by
  have ancestry := js_stack_certified_candidate_extension_ancestry_l Z extension oldOrdinal
    oldTree newTree oldMovesTable oldRowDomain oldActivePayload oldSubset oldAncestry
    newRegistration
  exact js_stack_candidate_native_least_stage_incidence_l (selected := newCandidates) Z
    (fun _ member => member) ancestry candidateMember candidateData

include Z in
theoremₛ js_stack_certified_candidate_extension_first_registration_row_l
    {ω root constructionLength treeOrder Q G E Owner rows passive Least
      rowCode rowIndex criticalPoint extenderCode τ : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (readLeast : ∀ row stage, M.PairMember (kp_pair_l (ZF.modelsKP Z)) row stage Least ↔
      Js_stack_candidate_native_least_stage_d ω Q E Owner rows constructionLength
        passive row stage)
    (total : ∀ row, M.mem row passive → ∃ stage, M.PairMember (kp_pair_l (ZF.modelsKP Z)) row stage Least)
    (rowPassive : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder Q G E Owner rows
        stage rowIndex rowCode criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint) :
    ∃ firstStage moveCode payloadCritical payloadLength payloadPredicate,
      M.mem firstStage constructionLength ∧
      Rd_entry_d firstStage rowCode rows ∧
      Rd_entry_d firstStage moveCode E ∧
      It_payload_d moveCode payloadCritical payloadLength payloadPredicate ∧
      Steel_indexed_application_d ω Q E Owner rows firstStage rowIndex ∧
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder Q G E Owner rows
        firstStage rowIndex rowCode criticalPoint extenderCode ∧
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  obtain_dep ⟨firstStage, leastMember⟩ := total rowCode rowPassive
  have atFirst := js_stack_candidate_native_least_stage_row_avoids_cofinality_l Z tree moves
    readLeast leastMember rowTag forbidden
  obtain_dep ⟨moveCode, payloadCritical, payloadLength, payloadPredicate, stageMember,
    rowEntry, moveEntry, payload, application, active, notCofinal⟩ := atFirst
  exact ⟨firstStage, moveCode, payloadCritical, payloadLength, payloadPredicate, stageMember,
    rowEntry, moveEntry, payload, application, active, notCofinal⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
