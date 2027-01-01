import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalLowCrossingOriginalStage


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The round-112 least crossing is consumed on the original comparison graph.
If the source and target ordinal stages are ordered, one of those actual stages
is a source-owned envelope for every low row.  In the source-small case this is
the published no-crossing theorem; in the target-small case it is the native
target function bound.  No pointwise rank premise is added. -/
theoremₛ js_cover_common_critical_low_row_original_uniform_stage_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' δ α η LowImage θ ζ C e bound : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (hfX : M.mem f X)
    (hf'Y : M.mem f' Y)
    (hAX : M.mem A X)
    (hAY : M.mem A Y)
    (hAD : M.MemberSubset A D)
    (ownerRank : V_d (kp_pair_l (ZF.modelsKP Z)) δ OwnerX)
    (ownerLimit : M.IsLimitOrdinal δ)
    (targetOwnerRank : V_d (kp_pair_l (ZF.modelsKP Z)) η OwnerY)
    (targetOwnerLimit : M.IsLimitOrdinal η)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP Z)) α X)
    (sourceBelow : M.mem α δ)
    (sourceBelowTargetOwner : M.mem α η)
    (sourceBelowCritical : M.mem α κ)
    (targetRank : V_d (kp_pair_l (ZF.modelsKP Z)) ζ Y)
    (stageRank : V_d (kp_pair_l (ZF.modelsKP Z)) θ LowImage)
    (stageBelowTarget : M.mem θ ζ)
    (stageBelowCritical : M.mem θ κ)
    (hC : M.mem C OwnerX)
    (graphBound : ∀ p, M.mem p π →
      ∃ u, M.mem u C ∧ ∃ v, M.mem v C ∧ KPair_d M p u v)
    (heY : M.mem e Y)
    (hboundY : M.mem bound Y)
    (rowCode : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e A bound)
    (graphImage : Rd_entry_d f f' π) :
    (∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x LowImage) ∨
      ∃ β Envelope,
        V_d (kp_pair_l (ZF.modelsKP Z)) β Envelope ∧
        M.mem β δ ∧
        M.MemberSubset Envelope Y ∧
        (∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x Envelope) ∧
        M.mem θ α ∧
        ((β = α ∧ Envelope = X) ∨ (β = ζ ∧ Envelope = Y)) := by
  classical
  rcases js_cover_common_critical_low_row_original_stage_end_to_end_l Z owner
      targetTransitive ownerModel targetModel compare critical κBelowHigh source target
      hnω hD hf hf' hfX hf'Y hAX hAY hAD ownerRank ownerLimit targetOwnerRank
      targetOwnerLimit sourceRank sourceBelow sourceBelowTargetOwner sourceBelowCritical
      targetRank stageRank stageBelowTarget stageBelowCritical hC graphBound heY hboundY
      rowCode graphImage with hNoCross | hCross
  · exact Or.inl hNoCross
  · obtain_dep ⟨σ, B, B', g, g', U, V, k, x₀,
      _hσOwner, _hσπ, _hBX, _hB'Y, _hgX, _hg'Y, _hgOwner, _hg'Owner,
      _hgFn, _hg'Fn, _hgRead, _hg'Read,
      _hUOwner, _hVOwner, _hkOwner, _hkFn, _uRead, _vRead, _kRead, _kBij,
      hθα, _hακ, _hXOwnerY, _hLowSubsetX, _crossing⟩ := hCross
    have lowInX : ∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x X :=
      js_cover_common_critical_low_row_no_crossing_of_source_rank_le_stage_l Z
        (K' := K') (S := S) owner
        targetTransitive ownerModel targetModel compare critical κBelowHigh source
        hnω hD hf hf' hfX hf'Y hAX hAY hAD ownerRank ownerLimit
        targetOwnerRank targetOwnerLimit sourceRank sourceBelow sourceBelowTargetOwner
        sourceBelowCritical sourceRank (fun _ h => h) graphImage
    have fnF' := hf'.at_l Z.1 hD
    have lowInY : ∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x Y :=
      fun _i x _hiA hix => (fnF'.bound_l hix).2
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z)
        (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) sourceRank) (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) targetRank) with hEq | hαζ | hζα
    · subst ζ
      have hXY : X = Y := ZF.v_unique_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank targetRank
      refine Or.inr ⟨α, X, sourceRank, sourceBelow, ?_, lowInX, hθα,
        Or.inl ⟨rfl, rfl⟩⟩
      exact fun x hx => hXY ▸ hx
    · refine Or.inr ⟨α, X, sourceRank, sourceBelow, ?_, lowInX, hθα,
        Or.inl ⟨rfl, rfl⟩⟩
      exact ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank targetRank
        ((v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) targetRank).transitive.memberSubset hαζ)
    · refine Or.inr ⟨ζ, Y, targetRank, ?_, ?_, lowInY, hθα,
        Or.inr ⟨rfl, rfl⟩⟩
      · exact (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) ownerRank).transitive α sourceBelow ζ hζα
      · exact fun _ h => h

/-- Consume the uniform original-rank stage and feed it to the published
bounded-low graph producer, then to the published evidence consumer.  The
covered coordinate set, both native row graphs, and the original comparison
graph are unchanged. -/
theoremₛ js_cover_common_critical_low_row_original_uniform_envelope_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' A₀ δ α η LowImage θ ζ C e bound : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (hfX : M.mem f X)
    (hf'Y : M.mem f' Y)
    (hAX : M.mem A X)
    (hAY : M.mem A Y)
    (hAD : M.MemberSubset A D)
    (ownerRank : V_d (kp_pair_l (ZF.modelsKP Z)) δ OwnerX)
    (ownerLimit : M.IsLimitOrdinal δ)
    (targetOwnerRank : V_d (kp_pair_l (ZF.modelsKP Z)) η OwnerY)
    (targetOwnerLimit : M.IsLimitOrdinal η)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP Z)) α X)
    (sourceBelow : M.mem α δ)
    (sourceBelowTargetOwner : M.mem α η)
    (sourceBelowCritical : M.mem α κ)
    (targetRank : V_d (kp_pair_l (ZF.modelsKP Z)) ζ Y)
    (stageRank : V_d (kp_pair_l (ZF.modelsKP Z)) θ LowImage)
    (stageBelowTarget : M.mem θ ζ)
    (stageBelowCritical : M.mem θ κ)
    (hC : M.mem C OwnerX)
    (graphBound : ∀ p, M.mem p π →
      ∃ u, M.mem u C ∧ ∃ v, M.mem v C ∧ KPair_d M p u v)
    (heY : M.mem e Y)
    (hboundY : M.mem bound Y)
    (rowCode : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e A bound)
    (graphImage : Rd_entry_d f f' π)
    (hA₀Owner : M.mem A₀ OwnerX)
    (low : M.MemberSubset A₀ A) :
    (∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x LowImage) ∨
      ∃ β Envelope B B' g g' U V k,
        V_d (kp_pair_l (ZF.modelsKP Z)) β Envelope ∧
        M.mem β δ ∧
        M.MemberSubset Envelope Y ∧
        (∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x Envelope) ∧
        M.mem θ α ∧
        ((β = α ∧ Envelope = X) ∨ (β = ζ ∧ Envelope = Y)) ∧
        M.mem g OwnerX ∧ M.mem g' OwnerX ∧
        Fn0_d A B g ∧ Fn0_d A B' g' ∧
        (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
        (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
        M.mem U OwnerX ∧ M.mem V OwnerX ∧ M.mem k OwnerX ∧
        Fn0_d U V k ∧
        (∀ x, M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g) ∧
        (∀ y, M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g') ∧
        (∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π) ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V := by
  classical
  rcases js_cover_common_critical_low_row_original_uniform_stage_l Z owner
      targetTransitive ownerModel targetModel compare critical κBelowHigh source target
      hnω hD hf hf' hfX hf'Y hAX hAY hAD ownerRank ownerLimit targetOwnerRank
      targetOwnerLimit sourceRank sourceBelow sourceBelowTargetOwner sourceBelowCritical
      targetRank stageRank stageBelowTarget stageBelowCritical hC graphBound heY hboundY
      rowCode graphImage with hNoCross | hStage
  · exact Or.inl hNoCross
  · obtain_dep ⟨β, Envelope, hRank, hBelow, hSubset, hBound, hθα, hCase⟩ := hStage
    have evidence := js_cover_common_critical_bounded_low_comparison_code_l Z owner
      targetTransitive ownerModel targetModel compare critical κBelowHigh source target
      hnω hD hf hf' hfX hf'Y hAX hAY hAD ownerRank ownerLimit
      sourceRank sourceBelow hRank hBelow hSubset hBound hA₀Owner low graphImage
    obtain_dep ⟨B, B', g, g', U, V, k,
      hgOwner, hg'Owner, hgFn, hg'Fn, hgRead, hg'Read,
      hUOwner, hVOwner, hkOwner, hkFn, uRead, vRead, kRead, kBij⟩ :=
      js_cover_common_critical_ordinal_stage_low_graph_evidence_consumer_l Z evidence
    exact Or.inr ⟨β, Envelope, B, B', g, g', U, V, k,
      hRank, hBelow, hSubset, hBound, hθα, hCase,
      hgOwner, hg'Owner, hgFn, hg'Fn, hgRead, hg'Read,
      hUOwner, hVOwner, hkOwner, hkFn, uRead, vRead, kRead, kBij⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
