import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedExtendedCandidateAncestry
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackTauRestrictedLeastOriginalRow

/-! # 4.19: new-candidate registration from actual cuts

The successor row registration supplies an old construction source for the new
row.  The old and new construction row sets are therefore equal.  Native
Jensen layers and height totality select an old anchor above the fresh
candidate, and the existing exact-cut theorem supplies the anchor's passive
cut.  The resulting registration is consumed by the extended-ancestry theorem.
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- A passive row of a fresh successor candidate is either an old construction
row or the row registered at the current successor stage. -/
theoremₛ js_stack_candidate_passive_row_old_or_new_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates newRow newIndex newPoint newExtender
      constructionRows candidateCode height passive : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows oldCandidates newCandidates newRow newIndex
      newPoint newExtender)
    (oldRowDomain : ∀ {stage row}, Rd_entry_d stage row oldRows → M.mem stage oldLength)
    (readConstruction : ∀ row, M.mem row constructionRows ↔ ∃ stage index,
      M.mem stage newLength ∧ Rd_entry_d stage row newRows ∧
      Steel_indexed_application_d ω newModels newMoves newOwners newRows stage index)
    (candidateMember : M.mem candidateCode newCandidates)
    (candidateFresh : ¬ M.mem candidateCode oldCandidates)
    (cut : Je_seq_passive_cut_d constructionRows height passive) :
    ∀ row, M.mem row passive →
      row = newRow ∨ ∃ stage, M.mem stage oldLength ∧ Rd_entry_d stage row oldRows := by
  intro row rowPassive
  have rowConstruction := ((cut row).mp rowPassive).1
  obtain_dep ⟨stage, index, stageMem, rowEntry, _application⟩ :=
    (readConstruction row).mp rowConstruction
  cases extension with
  | successor step ownerRows rows formed newApplication newTag =>
      rcases (step.1 stage).mp stageMem with stageOld | sameStage
      · refine Or.inr ⟨stage, stageOld, ?_⟩
        rcases (rows stage row).mp rowEntry with oldRow | fresh
        · exact oldRow
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) oldLength
            (fresh.1 ▸ stageOld)).elim
      · have stageEq : stage = oldLength :=
          Z.1.eq_of_same_members stage oldLength sameStage
        subst stage
        rcases (rows oldLength row).mp rowEntry with oldRow | fresh
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) oldLength
            (oldRowDomain oldRow)).elim
        · exact Or.inl fresh.2
  | limit step moveEq oldLimit ownerRows rows familyOld =>
      exact (candidateFresh (familyOld candidateCode candidateMember)).elim

include Z in
/-- Produce the concrete registration consumed by new-family ancestry.  The
anchor, its indexed passive sequence, both cuts, the top rows, the native
height data, and the old/new row split are all derived rather than assumed. -/
theoremₛ js_stack_new_candidate_registration_of_cuts_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates candidateBound newRow newIndex newPoint newExtender
      candidateCode carrier height passive top oldConstruction newConstruction
      stackHeight : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows oldCandidates newCandidates newRow newIndex
      newPoint newExtender)
    (oldOrdinal : M.IsOrdinal oldLength)
    (oldTree : It_tree_core_d Z ω root oldLength oldOrder oldModels oldMaps oldMoves)
    (newTree : It_tree_core_d Z ω root newLength newOrder newModels newMaps newMoves)
    (oldMovesTable : Steel_indexed_moves_d Z ω oldModels oldMoves oldOwners oldRows)
    (oldRowDomain : ∀ {stage row}, Rd_entry_d stage row oldRows → M.mem stage oldLength)
    (oldHigher : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s oldCandidates ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (oldComparable : ∀ {r s X η P A Y ζ Q B}, M.mem r oldCandidates →
      M.mem s oldCandidates → Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (oldAncestry : Js_stack_candidate_row_ancestry_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows oldCandidates)
    (readOld : ∀ row, M.mem row oldConstruction ↔ ∃ stage index,
      M.mem stage oldLength ∧ Rd_entry_d stage row oldRows ∧
      Steel_indexed_application_d ω oldModels oldMoves oldOwners oldRows stage index)
    (readNew : ∀ row, M.mem row newConstruction ↔ ∃ stage index,
      M.mem stage newLength ∧ Rd_entry_d stage row newRows ∧
      Steel_indexed_application_d ω newModels newMoves newOwners newRows stage index)
    (formation : Js_stack_tau_restricted_formation_certificate_d oldCandidates newRows
      oldLength newRow newIndex)
    (hw : M.IsOmega ω)
    (candidateMember : M.mem candidateCode newCandidates)
    (candidateFresh : ¬ M.mem candidateCode oldCandidates)
    (boundMem : M.mem candidateCode candidateBound)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (newNative : ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
      Ja_value_d oldConstruction β carrier ∧ Ra_height_d height carrier ∧
      Ra_cut_d oldConstruction carrier passive)
    (oldNative : ∀ {c X η P A}, M.mem c oldCandidates → Rd_quad_d c X η P A →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal η ∧
        Ja_value_d oldConstruction β X ∧ Ra_height_d η X)
    (newCut : Je_seq_passive_cut_d newConstruction height passive)
    (newTop : Js_stack_top_rows_d newConstruction height top)
    (heightBelow : M.mem height stackHeight)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X η P A,
      M.mem c oldCandidates ∧ Rd_quad_d c X η P A ∧ M.mem i η) :
    ∃ anchorCode anchorCarrier anchorHeight anchorPassive anchorTop,
      Js_stack_new_candidate_registration_d oldLength newRow oldRows oldCandidates
        newCandidates candidateCode carrier height passive top anchorCode anchorCarrier
        anchorHeight anchorPassive anchorTop candidateBound := by
  obtain_dep ⟨previousCandidate, previousCarrier, previousHeight, previousPassive,
    previousTop, _β, _N, previousMember, previousData, newRowPassive,
    _newIndexBelow, _archiveMember, _archive⟩ := formation
  have newRowOld : M.mem newRow oldConstruction := by
    obtain_dep ⟨stage, index, stageMem, rowEntry, application⟩ :=
      oldAncestry.2 previousMember previousData newRowPassive
    exact (readOld newRow).mpr ⟨stage, index, stageMem, rowEntry, application⟩
  have rowsEq : ∀ row, M.mem row newConstruction ↔ M.mem row oldConstruction := by
    cases extension with
    | successor step ownerRows rows formed newApplication newTag =>
        intro row
        constructor
        · intro rowNew
          obtain_dep ⟨stage, index, stageMem, rowEntry, application⟩ :=
            (readNew row).mp rowNew
          rcases (step.1 stage).mp stageMem with stageOld | sameStage
          · have oldRow : Rd_entry_d stage row oldRows := by
              rcases (rows stage row).mp rowEntry with oldRow | fresh
              · exact oldRow
              · exact (KP.mem_irrefl_d (ZF.modelsKP Z) oldLength
                  (fresh.1 ▸ stageOld)).elim
            have oldApplication :=
              Js_stack_certified_candidate_extension_d.new_application_old_l Z
                (.successor (root := root) step ownerRows rows formed newApplication newTag) oldTree newTree
                stageOld application
            exact (readOld row).mpr ⟨stage, index, stageOld, oldRow, oldApplication⟩
          · have stageEq : stage = oldLength :=
              Z.1.eq_of_same_members stage oldLength sameStage
            subst stage
            rcases (rows oldLength row).mp rowEntry with oldRow | fresh
            · exact (KP.mem_irrefl_d (ZF.modelsKP Z) oldLength
                (oldRowDomain oldRow)).elim
            · exact fresh.2.symm ▸ newRowOld
        · intro rowOld
          obtain_dep ⟨stage, index, stageOld, rowEntry, application⟩ :=
            (readOld row).mp rowOld
          have newOrdinal := Js_stack_certified_candidate_extension_d.new_length_ordinal_l Z
            (.successor (root := root) step ownerRows rows formed newApplication newTag) oldOrdinal
          have lengthMem := Js_stack_certified_candidate_extension_d.length_mem_l Z
            (.successor (root := root) step ownerRows rows formed newApplication newTag)
          have stageNew := newOrdinal.transitive oldLength lengthMem stage stageOld
          exact (readNew row).mpr ⟨stage, index, stageNew,
            Js_stack_certified_candidate_extension_d.row_into_l Z
              (.successor (root := root) step ownerRows rows formed newApplication newTag) rowEntry,
            Js_stack_certified_candidate_extension_d.old_application_lift_l Z
              (.successor (root := root) step ownerRows rows formed newApplication newTag) application⟩
    | limit step moveEq oldLimit ownerRows rows familyOld =>
        exact (candidateFresh (familyOld candidateCode candidateMember)).elim
  obtain_dep ⟨β, oβ, oh, newLevel, newHeight, newNativeCut⟩ := newNative
  have newLayer : Ra_level_d passive carrier :=
    ⟨β, oβ, ja_value_trace_l (ZF.models_kpi_l Z) oβ newLevel newNativeCut⟩
  obtain_dep ⟨anchorCode, anchorCarrier, anchorHeight, anchorPassive, anchorTop,
    anchorMember, anchorData, heightAnchor⟩ := heights height heightBelow
  obtain_dep ⟨γ, oγ, ohAnchor, anchorLevel, anchorHeightRead⟩ :=
    oldNative anchorMember anchorData
  have heightSubset : M.MemberSubset height anchorHeight :=
    ohAnchor.transitive height heightAnchor
  have ordinalInto (x : M.Domain) (hx : M.mem x carrier) (ox : M.IsOrdinal x) :
      M.mem x anchorCarrier :=
    ((anchorHeightRead x).mp (heightSubset x ((newHeight x).mpr ⟨hx, ox⟩))).1
  have leIndex : M.MemberSubset β γ :=
    ja_index_le_of_ordinals_l Z hw oβ oγ newLevel anchorLevel ordinalInto
  have carrierBelow : M.mem carrier anchorCarrier := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oβ oγ with eq | βγ | γβ
    · subst γ
      have carrierEq := ja_value_unique_l (ZF.models_kpi_l Z) newLevel anchorLevel
      subst carrier
      have heightEq := Z.1.eq_of_same_members height anchorHeight
        (fun x => (newHeight x).trans (anchorHeightRead x).symm)
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) anchorHeight
        (heightEq ▸ heightAnchor)).elim
    · exact ja_value_mem_l (ZF.models_kpi_l Z) βγ newLevel anchorLevel
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) γ (leIndex γ γβ)).elim
  have oldHeightOrdinal {r X η P A} (member : M.mem r oldCandidates)
      (data : Rd_quad_d r X η P A) : M.IsOrdinal η := by
    obtain_dep ⟨_β, _oβ, oη, _level, _height⟩ := oldNative member data
    exact oη
  have anchorCutOld : Je_seq_passive_cut_d oldConstruction anchorHeight anchorPassive :=
    js_stack_construction_candidate_cut_l Z oldTree oldMovesTable oldHeightOrdinal
      oldHigher oldComparable oldAncestry readOld anchorMember anchorData
  have anchorCutNew : Je_seq_passive_cut_d newConstruction anchorHeight anchorPassive := by
    intro row
    rw [rowsEq row]
    exact anchorCutOld row
  have anchorIndexed : Je_seq_indexed_d anchorPassive := by
    intro row rowAnchor
    obtain_dep ⟨stage, index, _stageMem, rowEntry, application⟩ :=
      oldAncestry.2 anchorMember anchorData rowAnchor
    obtain_dep ⟨_c, _A, selectedRow, _p, κ, _L, _F, H, _hc, _hA, selectedEntry, _rA,
      tag, _hp, _payload, ordinal, _restriction⟩ := application
    have sameRow : selectedRow = row :=
      oldMovesTable.row_function.2 stage selectedRow row selectedEntry rowEntry
    subst selectedRow
    exact ⟨index, κ, H, ordinal, tag⟩
  have passiveCut : Je_seq_passive_cut_d anchorPassive height passive :=
    js_stack_passive_cut_nested_l heightSubset newCut anchorCutNew
  have topRows : Js_stack_top_rows_d anchorPassive height top :=
    js_stack_top_rows_of_passive_cut_l heightAnchor newTop anchorCutNew
  have passiveSplit := js_stack_candidate_passive_row_old_or_new_l Z extension oldRowDomain
    readNew candidateMember candidateFresh newCut
  refine ⟨anchorCode, anchorCarrier, anchorHeight, anchorPassive, anchorTop, ?_⟩
  exact ⟨candidateMember, candidateFresh, boundMem, candidateData, anchorMember,
    anchorData, carrierBelow, heightAnchor, anchorIndexed, passiveCut, topRows,
    newLayer, newHeight, oh, passiveSplit⟩

include Z in
/-- Consume the cut-derived registration in the existing extended-ancestry
theorem.  This is the downstream consumer of the concrete certificate. -/
theoremₛ js_stack_certified_candidate_extension_ancestry_of_cuts_l
    {ω root oldLength oldOrder oldModels oldMaps oldMoves oldOwners oldRows
      newLength newOrder newModels newMaps newMoves newOwners newRows
      oldCandidates newCandidates candidateBound newRow newIndex newPoint newExtender
      oldConstruction newConstruction stackHeight : M.Domain}
    (extension : Js_stack_certified_candidate_extension_d Z ω root oldLength oldOrder
      oldModels oldMaps oldMoves oldOwners oldRows newLength newOrder newModels
      newMaps newMoves newOwners newRows oldCandidates newCandidates newRow newIndex
      newPoint newExtender)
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
    (readOld : ∀ row, M.mem row oldConstruction ↔ ∃ stage index,
      M.mem stage oldLength ∧ Rd_entry_d stage row oldRows ∧
      Steel_indexed_application_d ω oldModels oldMoves oldOwners oldRows stage index)
    (readNew : ∀ row, M.mem row newConstruction ↔ ∃ stage index,
      M.mem stage newLength ∧ Rd_entry_d stage row newRows ∧
      Steel_indexed_application_d ω newModels newMoves newOwners newRows stage index)
    (formation : Js_stack_tau_restricted_formation_certificate_d oldCandidates newRows
      oldLength newRow newIndex)
    (hw : M.IsOmega ω)
    (oldHigher : ∀ {r X η P A}, M.mem r oldCandidates → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s oldCandidates ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (oldComparable : ∀ {r s X η P A Y ζ Q B}, M.mem r oldCandidates →
      M.mem s oldCandidates → Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (oldNative : ∀ {c X η P A}, M.mem c oldCandidates → Rd_quad_d c X η P A →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal η ∧
        Ja_value_d oldConstruction β X ∧ Ra_height_d η X)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X η P A,
      M.mem c oldCandidates ∧ Rd_quad_d c X η P A ∧ M.mem i η)
    (newCutEvidence : ∀ {c X η P A}, M.mem c newCandidates →
      ¬ M.mem c oldCandidates → Rd_quad_d c X η P A →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal η ∧
        Ja_value_d oldConstruction β X ∧ Ra_height_d η X ∧ Ra_cut_d oldConstruction X P ∧
        Je_seq_passive_cut_d newConstruction η P ∧ Js_stack_top_rows_d newConstruction η A ∧
        M.mem η stackHeight ∧ M.mem c candidateBound) :
    Js_stack_candidate_row_ancestry_d Z ω root newLength newOrder newModels newMaps
      newMoves newOwners newRows newCandidates := by
  refine js_stack_certified_candidate_extension_ancestry_l Z (candidateBound := candidateBound) extension oldOrdinal oldTree
    newTree oldMovesTable oldRowDomain oldActivePayload oldSubset oldAncestry ?_
  intro c X η P A member fresh data
  obtain_dep ⟨β, oβ, oη, level, heightRead, nativeCut, cut, top, heightBelow, boundMem⟩ :=
    newCutEvidence member fresh data
  obtain ⟨anchorCode, anchorCarrier, anchorHeight, anchorPassive, anchorTop, registration⟩ :=
    js_stack_new_candidate_registration_of_cuts_l Z extension oldOrdinal oldTree newTree
    oldMovesTable oldRowDomain oldHigher oldComparable oldAncestry readOld readNew formation hw
    member fresh boundMem data ⟨β, oβ, oη, level, heightRead, nativeCut⟩ oldNative cut top
    heightBelow heights
  exact ⟨anchorCode, anchorCarrier, anchorHeight, anchorPassive, anchorTop, registration⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
