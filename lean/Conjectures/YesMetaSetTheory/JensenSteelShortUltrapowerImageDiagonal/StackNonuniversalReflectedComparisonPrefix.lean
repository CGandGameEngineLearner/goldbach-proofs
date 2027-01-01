import Conjectures.YesMetaSetTheory.JensenSteelFiniteTerminalComparison.StackNonuniversalReflectedSegment
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonDisagreementIndex

/-! # Jensen–Steel 4.24 Claim 1 的原比较后继初段 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- 同步阶段的原右步在临界点 `α` 施加扩张子。它的完成索引在右末模型中
    保持基数性，所以左末模型的内部 `α⁺` 不超过这个索引。首次分歧的低段
    一致性给出一个共同的被动后继截段。 -/
private theoremₛ js_stack_nonuniversal_comparison_successor_prefix_l
    {ω root len T Q J moves owners rows α Ω l payloadCode ν U
      earlyCode earlyRel N₀ E θ₀ G₀ B₀ lastCode lastRel N κN FN
      R r Rseq F Rmem lam : M.Domain}
    (tree : It_tree_core_d Z ω root len T Q J moves)
    (lastStage : M.SuccessorOf len Ω)
    (lastRow : Rd_entry_d Ω lastCode Q) (lastTag : KPair_d M lastCode N lastRel)
    (originalEarly : Rd_entry_d α earlyCode Q) (earlyModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) earlyCode N₀ earlyRel)
    (earlyTransitive : M.TransitiveSet N₀) (oθ₀ : M.IsOrdinal θ₀)
    (earlyPassive : Je_seq_passive_cut_d E θ₀ G₀) (earlyTop : Js_stack_top_rows_d E θ₀ B₀)
    (ownerFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) owners) (sequenceRow : Rd_entry_d α E owners)
    (moveRow : Rd_entry_d α payloadCode moves) (payload : It_payload_d payloadCode α ν U)
    (application : Steel_indexed_application_d ω Q moves owners rows α l)
    (selectedEarly : ∀ p, Rd_entry_d α p rows → M.mem p E → M.mem p G₀ ∨ M.mem p B₀)
    (firstDifference : Js_cover_first_disagreement_d Rseq E l)
    (normalCardinal : M.mem α Ω → Steel_indexed_application_d ω Q moves owners rows α l →
      Rd_entry_d Ω lastCode Q → KPair_d M lastCode N lastRel →
      M.mem l N ∧ ∀ ζ f, M.mem ζ l → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ l)
    (lastSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κN FN N lastRel) (leftIncluded : M.MemberSubset R N)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω α F R Rmem) (next : Js_internal_cardinal_successor_d Z R α lam)
    (oRIndex : M.IsOrdinal r) (ownerLevel : Ja_value_d Rseq r R)
    (ownerIndexed : Je_seq_indexed_d Rseq) (earlyIndexed : Je_seq_indexed_d E) :
    M.MemberSubset lam θ₀ ∧
      ∃ P, Je_seq_passive_cut_d Rseq lam P ∧ Je_seq_passive_cut_d E lam P := by
  obtain_dep ⟨j, _, activeCode, _, _, _, operation, κ, support, _, seq, row, ext,
    jLen, successor, _, codeEntry, _, _, _, operationEntry, stepPayload, active,
    seqEntry, rowEntry, owned, tag, restriction⟩ := application.original_step_l Z tree
  have sameCode := tree.diagram.model_function.2 α activeCode earlyCode codeEntry originalEarly
  have sameOperation := tree.move_function.2 α operation payloadCode operationEntry moveRow
  have sameSequence := ownerFunction.2 α seq E seqEntry sequenceRow
  subst activeCode operation seq
  have samePoint := (stepPayload.unique_l payload).1
  subst κ
  have localExtender := active.local_mem_l Z tree.omega earlyTransitive earlyModel stepPayload
  obtain_dep ⟨_, _, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨earlyCode, earlyModel⟩).mp localExtender
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have pointSupport : M.mem α support := pre.1.2.2.2.2.1
  have indexPosition : M.mem l θ₀ ∨ l = θ₀ := by
    rcases selectedEarly row rowEntry owned with passive | top
    · obtain_dep ⟨i, iθ₀, k, H, passiveTag⟩ := ((earlyPassive row).mp passive).2
      exact Or.inl ((tag.unique_l passiveTag).1.symm ▸ iθ₀)
    · obtain_dep ⟨k, H, topTag⟩ := ((earlyTop row).mp top).2
      exact Or.inr (tag.unique_l topTag).1
  have ol : M.IsOrdinal l :=
    indexPosition.elim (fun lt => oθ₀.mem lt) (fun same => same.symm ▸ oθ₀)
  have pointBelow : M.mem α l := restriction.elim (fun same => same.1 ▸ pointSupport)
    (fun proper => ol.transitive support proper.1 α pointSupport)
  have pointBeforeLast : M.mem α Ω := by
    rcases (lastStage j).mp jLen with earlier | same
    · have oΩ := tree.diagram.order.ordinal.mem lastStage.predecessor_mem
      exact oΩ.transitive j earlier α successor.predecessor_mem
    · exact (same α).mp successor.predecessor_mem
  obtain ⟨lN, internalCardinal⟩ := normalCardinal pointBeforeLast application lastRow lastTag
  obtain ⟨oLam, _, _, _, numbering⟩ := js_phalanx_internal_successor_numbering_l Z owner next
  have successorBound : M.MemberSubset lam l := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oLam ol with same | lt | gt
    · exact fun i hi => same ▸ hi
    · exact ol.transitive lam lt
    · obtain_dep ⟨f, fR, injection⟩ := numbering l gt
      exact (js_phalanx_no_small_injection_l Z lastSource ol lN internalCardinal
        α pointBelow f (leftIncluded f fR) injection).elim
  have indexBound : M.MemberSubset l θ₀ :=
    indexPosition.elim (fun lt => oθ₀.transitive l lt) (fun same i hi => same ▸ hi)
  obtain_dep ⟨a, C, _, _, limit, level, height⟩ :=
    js_phalanx_successor_canonical_prefix_l Z owner oRIndex ownerLevel next
  obtain_dep ⟨P, _, leftCut, rightCut, _, _, _, _, _⟩ :=
    stacking_shared_passive_prefix_l Z limit.1 level height successorBound ownerIndexed earlyIndexed
      (fun i k H p hi code => firstDifference.below i p k H hi code)
  exact ⟨fun i hi => indexBound i (successorBound i hi), P, leftCut, rightCut⟩

include Z in
/-- 在原比较的同步阶段读出后继截点以下的共同被动初段。沿同一反射图，
    现有的第一投射定理把该候选搬回原右末模型。 -/
theoremₛ js_stack_nonuniversal_candidate_from_reflected_comparison_l
    {ω α Ω μ root len T Q J moves owners rows l payloadCode ν U
      lastCode lastRel N κN FN θ G B X η P A
      H V c d Hmem Vmem π Q₀ earlyCode earlyRel N₀ E b θ₀ G₀ B₀
      R r Rseq F Rmem lam X₀ η₀ P₀ A₀ L₀ e Xmem₀ L : M.Domain}
    (tree : It_tree_core_d Z ω root len T Q J moves)
    (lastStage : M.SuccessorOf len Ω)
    (lastRow : Rd_entry_d Ω lastCode Q) (lastTag : KPair_d M lastCode N lastRel)
    (originalEarly : Rd_entry_d α earlyCode Q) (earlyModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) earlyCode N₀ earlyRel)
    (ownerFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) owners) (sequenceRow : Rd_entry_d α E owners)
    (moveRow : Rd_entry_d α payloadCode moves) (payload : It_payload_d payloadCode α ν U)
    (application : Steel_indexed_application_d ω Q moves owners rows α l)
    (selectedEarly : ∀ p, Rd_entry_d α p rows → M.mem p E → M.mem p G₀ ∨ M.mem p B₀)
    (firstDifference : Js_cover_first_disagreement_d Rseq E l)
    (normalCardinal : M.mem α Ω → Steel_indexed_application_d ω Q moves owners rows α l →
      Rd_entry_d Ω lastCode Q → KPair_d M lastCode N lastRel →
      M.mem l N ∧ ∀ ζ f, M.mem ζ l → M.mem f N → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ l)
    (lastSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κN FN N lastRel) (leftIncluded : M.MemberSubset R N)
    (trH : M.TransitiveSet H) (trV : M.TransitiveSet V)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H Hmem) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d V Vmem)
    (reflect : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H V π)
    (tableImage : Rd_entry_d Q₀ Q π) (nodeImage : Rd_entry_d α Ω π)
    (earlyRow : Rd_entry_d α earlyCode Q₀)
    (ob : M.IsOrdinal b) (oθ₀ : M.IsOrdinal θ₀)
    (earlyLevel : Ja_value_d E b N₀) (earlyHeight : Ra_height_d θ₀ N₀)
    (earlyPassive : Je_seq_passive_cut_d E θ₀ G₀) (earlyTop : Js_stack_top_rows_d E θ₀ B₀)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω α F R Rmem)
    (next : Js_internal_cardinal_successor_d Z R α lam)
    (oRIndex : M.IsOrdinal r) (ownerLevel : Ja_value_d Rseq r R)
    (ownerHeight : Ra_height_d Ω R)
    (ambientCardinal : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (μΩ : M.mem μ Ω)
    (smallShell : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) H μ)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) Rseq r)
    (ownerIndexed : Je_seq_indexed_d Rseq) (earlyIndexed : Je_seq_indexed_d E)
    (upperLevel : Ra_level_d P X) (oη : M.IsOrdinal η) (upperHeight : Ra_height_d η X)
    (upperTrace : Ra_cut_d P X L) (lowerPred : Spred_d (kp_pair_l (ZF.modelsKP Z)) e X₀ L₀ Xmem₀)
    (candidatePassive : Je_seq_passive_cut_d Rseq η₀ P₀)
    (candidateTop : Js_stack_top_rows_d Rseq η₀ A₀)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω e X₀ α)
    (candidateImage : Rd_entry_d X₀ X π) (heightImage : Rd_entry_d η₀ η π)
    (lastHeightImage : Rd_entry_d θ₀ θ π)
    (passiveImage : Rd_entry_d P₀ P π) (lastPassiveImage : Rd_entry_d G₀ G π)
    (topImage : Rd_entry_d A₀ A π) (lastTopImage : Rd_entry_d B₀ B π)
    (traceImage : Rd_entry_d L₀ L π) :
    Js_stack_candidate_reflection_d Z ω Ω Q θ G B X η P A ∧
      M.mem X N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η A := by
  obtain_dep ⟨earlyCut, shared, leftCut, rightCut⟩ :=
    js_stack_nonuniversal_comparison_successor_prefix_l Z tree lastStage lastRow lastTag
      originalEarly earlyModel (ja_value_trans_l (ZF.models_kpi_l Z) earlyLevel) oθ₀ earlyPassive earlyTop
      ownerFunction sequenceRow moveRow payload application selectedEarly firstDifference normalCardinal
      lastSource leftIncluded owner next oRIndex ownerLevel ownerIndexed earlyIndexed
  have agrees (i κ ext p : M.Domain) (hi : M.mem i lam) (tag : Rd_triple_d p i κ ext) :
      M.mem p Rseq ↔ M.mem p E := by
    have below : Je_seq_index_below_d p lam := ⟨i, hi, κ, ext, tag⟩
    exact ⟨fun hp => ((rightCut p).mp ((leftCut p).mpr ⟨hp, below⟩)).1,
      fun hp => ((leftCut p).mp ((rightCut p).mpr ⟨hp, below⟩)).1⟩
  exact js_stack_nonuniversal_candidate_from_small_reflection_l Z tree.diagram lastRow lastTag
    trH trV src dst reflect tableImage nodeImage earlyRow earlyModel.1.1 ob oθ₀ earlyLevel earlyHeight
    earlyPassive earlyTop earlyCut owner next oRIndex ownerLevel ownerHeight ambientCardinal μΩ
    smallShell acceptable ownerIndexed earlyIndexed agrees upperLevel oη upperHeight upperTrace lowerPred
    candidatePassive candidateTop projectum candidateImage heightImage lastHeightImage passiveImage
    lastPassiveImage topImage lastTopImage traceImage

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
