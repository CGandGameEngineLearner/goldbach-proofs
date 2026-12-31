import Conjectures.YesMetaSetTheory.JensenSteelCoveringOwnerAndPrefixArchives.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalLowCrossingBoundFromOriginalRanks
import YesMetaZFC.SetTheory.CumulativeFunction


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Replay the round-113 uniform-envelope rows on the original comparison.
The same native row graphs `g`, `g'` and the same downstairs map `k` are
consumed by the published bounded-low comparison-code consumer.  The output
is the missing restriction row of `k`, critical-point range exclusions,
and the direct exclusion of the critical comparison row from `k`. -/
theoremₛ js_cover_common_critical_downstairs_native_replay_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ Y A f f' A₀ g g' U V k δ α : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (hAD : M.MemberSubset A D)
    (ownerRank : V_d (kp_pair_l (ZF.modelsKP Z)) δ OwnerX)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP Z)) α X)
    (sourceBelow : M.mem α δ)
    (sourceBelowCritical : M.mem α κ)
    (low : M.MemberSubset A₀ A)
    (hgRead : ∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f)
    (hg'Read : ∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f')
    (hkFn : Fn0_d U V k)
    (uRead : ∀ x, M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g)
    (vRead : ∀ y, M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g')
    (kRead : ∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π)
    (graphImage : Rd_entry_d f f' π) :
    M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) k π U ∧
      ¬ M.mem κ U ∧
      ¬ M.mem high U ∧
      ¬ M.mem highImage V ∧
      ¬ Rd_entry_d high highImage k ∧
      ¬ Rd_entry_d κ highImage k ∧
      (∀ i x, M.mem i A₀ → Rd_entry_d i x g →
        ∃ y, Rd_entry_d i y g' ∧ Rd_entry_d x y k) ∧
      (∀ i y, M.mem i A₀ → Rd_entry_d i y g' →
        ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x y k) ∧
      (¬ ∃ i x y, M.mem i A₀ ∧ Rd_entry_d i x g ∧
        Rd_entry_d i y g' ∧ Rd_entry_d x y k ∧
        (x = κ ∨ x = high ∨ y = highImage)) := by
  classical
  have fnF := hf.at_l Z.1 hD
  have hXOwner : M.mem X OwnerX :=
    ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank ownerRank sourceBelow
  have shift := js_cover_common_critical_shift_function_graph_image_l Z owner
    targetTransitive ownerModel targetModel compare critical κBelowHigh source hXOwner
    hnω hD hf hf' graphImage
  have sourceRead : ∀ i x, M.mem i A₀ → Rd_entry_d i x g →
      ∃ x', Rd_entry_d i x' g' ∧ Rd_entry_d x x' π := by
    intro i x hiA₀ hig
    have hiD : M.mem i D := hAD i (low i hiA₀)
    have hif : Rd_entry_d i x f := ((hgRead i x).mp hig).2
    obtain_dep ⟨x', hxx', hix'⟩ := shift.forward i x hiD hif
    exact ⟨x', (hg'Read i x').mpr ⟨low i hiA₀, hix'⟩, hxx'⟩
  have targetRead : ∀ i x', M.mem i A₀ → Rd_entry_d i x' g' →
      ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x x' π := by
    intro i x' hiA₀ hig'
    have hiD : M.mem i D := hAD i (low i hiA₀)
    have hif' : Rd_entry_d i x' f' := ((hg'Read i x').mp hig').2
    obtain_dep ⟨x, hxx', hix⟩ := shift.backward i x' hiD hif'
    exact ⟨x, (hgRead i x).mpr ⟨low i hiA₀, hix⟩, hxx'⟩
  obtain_dep ⟨kBij, forward, backward⟩ :=
    js_cover_common_critical_bounded_low_comparison_code_consumer_l Z
      compare hkFn uRead vRead kRead sourceRead targetRead
  have hκU : ¬ M.mem κ U := by
    intro hκU
    obtain_dep ⟨i, _hiA₀, hig⟩ := (uRead κ).mp hκU
    have hif : Rd_entry_d i κ f := ((hgRead i κ).mp hig).2
    have hκX : M.mem κ X := (fnF.bound_l hif).2
    have hκOrd : M.IsOrdinal κ := critical.ordinal.mem κBelowHigh
    have hκα : M.mem κ α :=
      ZF.v_ordinal_height_l Z sourceRank hκOrd hκX
    have hκκ : M.mem κ κ :=
      hκOrd.transitive α sourceBelowCritical κ hκα
    exact KP.mem_irrefl_d (ZF.modelsKP Z) κ hκκ
  have hUX : M.MemberSubset U X := by
    intro x hxU
    obtain_dep ⟨i, _hiA₀, hig⟩ := (uRead x).mp hxU
    exact (fnF.bound_l ((hgRead i x).mp hig).2).2
  have hHighU : ¬ M.mem high U := by
    intro hhighU
    have hhighX : M.mem high X := hUX high hhighU
    have hhighα : M.mem high α :=
      ZF.v_ordinal_height_l Z sourceRank critical.ordinal hhighX
    have hαhigh : M.mem α high :=
      critical.ordinal.transitive κ κBelowHigh α sourceBelowCritical
    exact KP.mem_irrefl_d (ZF.modelsKP Z) high
      (critical.ordinal.transitive α hαhigh high hhighα)
  have hCriticalHigh : ¬ Rd_entry_d high highImage k := by
    intro hhighImage
    exact hHighU ((kRead high highImage).mp hhighImage).1
  have hCritical : ¬ Rd_entry_d κ highImage k := by
    intro hκhigh
    exact hκU ((kRead κ highImage).mp hκhigh).1
  have hHighV : ¬ M.mem highImage V := by
    intro hhighV
    obtain_dep ⟨x, _hxU, hxk⟩ := kBij.2 highImage hhighV
    have hxπ : Rd_entry_d x highImage π := ((kRead x highImage).mp hxk).2
    have hxHigh : x = high := compare.1.2 x high highImage hxπ critical.image
    exact hCriticalHigh (hxHigh ▸ hxk)
  have hkRestrict : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) k π U := by
    refine ⟨(fn0_function_l (ZF.modelsKP Z) hkFn).1.1, ?_⟩
    intro x y
    exact kRead x y
  have hNoCriticalRows : ¬ ∃ i x y, M.mem i A₀ ∧
      Rd_entry_d i x g ∧ Rd_entry_d i y g' ∧ Rd_entry_d x y k ∧
      (x = κ ∨ x = high ∨ y = highImage) := by
    rintro ⟨i, x, y, hiA₀, hig, hig', hxk, hcritical⟩
    have hxU : M.mem x U := (uRead x).mpr ⟨i, hiA₀, hig⟩
    have hyV : M.mem y V := (vRead y).mpr ⟨i, hiA₀, hig'⟩
    rcases hcritical with hxκ | hxHigh | hyHigh
    · exact hκU (hxκ ▸ hxU)
    · exact hHighU (hxHigh ▸ hxU)
    · exact hHighV (hyHigh ▸ hyV)
  exact ⟨kBij, hkRestrict, hκU, hHighU, hHighV, hCriticalHigh, hCritical,
    forward, backward, hNoCriticalRows⟩

/-- End-to-end downstairs consumer for Claim 5.23.  The no-crossing case is
handled by cases rather than assumed.  In the envelope case, the round-113
certificate is kept unchanged and the same `k` is given its native restriction
row and critical-point exclusions. -/
theoremₛ js_cover_common_critical_downstairs_from_uniform_envelope_l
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
    (∀ i x, M.mem i A → Rd_entry_d i x f' →
      M.mem x LowImage ∧ x ≠ highImage) ∨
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
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) k π U ∧
        ¬ M.mem κ U ∧
        ¬ M.mem high U ∧
        ¬ M.mem highImage V ∧
        ¬ Rd_entry_d high highImage k ∧
        ¬ Rd_entry_d κ highImage k ∧
        (∀ i x, M.mem i A₀ → Rd_entry_d i x g →
          ∃ y, Rd_entry_d i y g' ∧ Rd_entry_d x y k) ∧
        (∀ i y, M.mem i A₀ → Rd_entry_d i y g' →
          ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x y k) ∧
        (¬ ∃ i x y, M.mem i A₀ ∧ Rd_entry_d i x g ∧
          Rd_entry_d i y g' ∧ Rd_entry_d x y k ∧
          (x = κ ∨ x = high ∨ y = highImage)) := by
  classical
  rcases js_cover_common_critical_low_row_original_uniform_envelope_l Z owner
      targetTransitive ownerModel targetModel compare critical κBelowHigh source target
      hnω hD hf hf' hfX hf'Y hAX hAY hAD ownerRank ownerLimit targetOwnerRank
      targetOwnerLimit sourceRank sourceBelow sourceBelowTargetOwner sourceBelowCritical
      targetRank stageRank stageBelowTarget stageBelowCritical hC graphBound heY hboundY
      rowCode graphImage hA₀Owner low with hNoCross | hEnvelope
  · refine Or.inl ?_
    intro i x hiA hix
    refine ⟨hNoCross i x hiA hix, ?_⟩
    intro hxHigh
    have hixHigh : Rd_entry_d i highImage f' := hxHigh ▸ hix
    have fnF := hf.at_l Z.1 hD
    have hXOwner : M.mem X OwnerX :=
      ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank ownerRank sourceBelow
    have shift := js_cover_common_critical_shift_function_graph_image_l Z owner
      targetTransitive ownerModel targetModel compare critical κBelowHigh source hXOwner
      hnω hD hf hf' graphImage
    obtain_dep ⟨x₀, hx₀π, hix₀⟩ :=
      shift.backward i highImage (hAD i hiA) hixHigh
    have hx₀X : M.mem x₀ X := (fnF.bound_l hix₀).2
    have hx₀High : x₀ = high :=
      compare.1.2 x₀ high highImage hx₀π critical.image
    have hhighX : M.mem high X := hx₀High ▸ hx₀X
    have hhighα : M.mem high α :=
      ZF.v_ordinal_height_l Z sourceRank critical.ordinal hhighX
    have hαhigh : M.mem α high :=
      critical.ordinal.transitive κ κBelowHigh α sourceBelowCritical
    exact KP.mem_irrefl_d (ZF.modelsKP Z) high
      (critical.ordinal.transitive α hαhigh high hhighα)
  · obtain_dep ⟨β, Envelope, B, B', g, g', U, V, k,
      hRank, hBelow, hSubset, hBound, hθα, hCase,
      hgOwner, hg'Owner, hgFn, hg'Fn, hgRead, hg'Read,
      hUOwner, hVOwner, hkOwner, hkFn, uRead, vRead, kRead, _kBij⟩ := hEnvelope
    obtain_dep ⟨replayBij, hkRestrict, hκU, hHighU, hHighV,
      hCriticalHigh, hCritical, forward, backward, hNoCriticalRows⟩ :=
      js_cover_common_critical_downstairs_native_replay_l Z owner
        targetTransitive ownerModel targetModel compare critical κBelowHigh source
        hnω hD hf hf' hAD ownerRank sourceRank sourceBelow sourceBelowCritical
        low hgRead hg'Read hkFn uRead vRead kRead graphImage
    exact Or.inr ⟨β, Envelope, B, B', g, g', U, V, k,
      hRank, hBelow, hSubset, hBound, hθα, hCase,
      hgOwner, hg'Owner, hgFn, hg'Fn, hgRead, hg'Read,
      hUOwner, hVOwner, hkOwner, hkFn, uRead, vRead, kRead, replayBij,
      hkRestrict, hκU, hHighU, hHighV, hCriticalHigh, hCritical,
      forward, backward, hNoCriticalRows⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
