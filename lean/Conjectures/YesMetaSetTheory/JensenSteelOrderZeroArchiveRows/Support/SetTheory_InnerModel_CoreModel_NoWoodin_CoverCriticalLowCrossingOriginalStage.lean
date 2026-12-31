import Conjectures.YesMetaSetTheory.JensenSteelCollapsingLowJensenGap.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalOriginalCopyRestriction
import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalOrdinalLowComparisonEnvelope


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The original target model either has no low-row crossing of the proposed
ordinal stage, or its least coded crossing comes from a source value in the
common fixed source segment.  In the latter case the proposed stage is
strictly below the source segment rank, so the internal envelope must be
raised to that source segment. -/
theoremₛ js_cover_common_critical_low_row_original_stage_decision_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' δ α η LowImage θ ζ e bound : M.Domain}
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
    (heY : M.mem e Y)
    (hboundY : M.mem bound Y)
    (rowCode : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e A bound)
    (graphImage : Rd_entry_d f f' π) :
    (∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x LowImage) ∨
      ∃ i ρ x,
        M.mem i A ∧
        Rd_entry_d i ρ e ∧
        Rd_entry_d i x f' ∧
        ¬ M.mem x LowImage ∧
        (∀ j σ y,
          M.mem j A →
          Rd_entry_d j σ e →
          M.mem σ ρ →
          Rd_entry_d j y f' →
          M.mem y LowImage) ∧
        M.mem x X ∧
        M.mem θ α := by
  classical
  have fnF := hf.at_l Z.1 hD
  have fnF' := hf'.at_l Z.1 hD
  obtain_dep ⟨_c, targetNative⟩ := target.code
  have smallω : Rf_small_d (kp_pair_l (ZF.modelsKP Z)) Y S ω :=
    target.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP Z)) targetNative target.omega_mem target.below
  obtain_dep ⟨_Ksep, separator⟩ := target.rebase_l target.omega_mem (fun _ h => h) smallω
  obtain_dep ⟨g, hgY, hg⟩ :=
    js_cover_common_critical_original_copy_restriction_l Z separator hf'Y hAY
  have fnG : Fn0_d A Y g := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain_dep ⟨i, x, pair⟩ := hg.1 p hp
      have entry : Rd_entry_d i x g := ⟨p, pair, hp⟩
      obtain_dep ⟨hiA, old⟩ := (hg.2 i x).mp entry
      exact ⟨i, hiA, x, (fnF'.bound_l old).2, pair⟩
    · intro i hiA
      obtain_dep ⟨x, hxY, old⟩ := fnF'.2.1 i (hAD i hiA)
      exact ⟨x, hxY, (hg.2 i x).mpr ⟨hiA, old⟩⟩
    · intro i hiA x hxY y hyY hx hy
      exact fnF'.2.2 i (hAD i hiA) x hxY y hyY
        ((hg.2 i x).mp hx).2 ((hg.2 i y).mp hy).2
  have hLowImageY : M.mem LowImage Y :=
    ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z stageRank targetRank stageBelowTarget
  rcases js_cover_common_critical_low_row_original_code_decision_l Z target hAY hgY
      fnG hLowImageY heY hboundY rowCode with hNoCross | hCross
  · exact Or.inl fun i x hiA hix => hNoCross i x hiA ((hg.2 i x).mpr ⟨hiA, hix⟩)
  · obtain_dep ⟨i, ρ, x, hiA, hiρe, hixg, hxNot, earlier⟩ := hCross
    have hixf' := ((hg.2 i x).mp hixg).2
    have hXOwner : M.mem X OwnerX :=
      ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank ownerRank sourceBelow
    have shift := js_cover_common_critical_shift_function_graph_image_l Z owner
      targetTransitive ownerModel targetModel compare critical κBelowHigh source hXOwner
      hnω hD hf hf' graphImage
    have sourceFixed := js_cover_common_critical_ordinal_stage_fixed_l Z owner
      targetTransitive ownerModel targetModel compare critical ownerRank ownerLimit
      targetOwnerRank targetOwnerLimit sourceRank sourceBelow sourceBelowTargetOwner
      (critical.ordinal.transitive κ κBelowHigh α sourceBelowCritical)
    obtain_dep ⟨x₀, hx₀π, hix₀⟩ := shift.backward i x (hAD i hiA) hixf'
    have hx₀X : M.mem x₀ X := (fnF.bound_l hix₀).2
    have hxx₀ : x = x₀ :=
      compare.1.1.1.2 x₀ x x₀ hx₀π (sourceFixed.2.2.2.2 x₀ hx₀X)
    have hxX : M.mem x X := hxx₀ ▸ hx₀X
    have hθα : M.mem θ α := by
      apply Classical.byContradiction
      intro hnot
      have hαθ : M.MemberSubset α θ := by
        rcases (critical.ordinal.mem κBelowHigh).compare_eq_l Z.1 sourceBelowCritical stageBelowCritical with
          hEq | hαθ | hθα
        · subst θ
          exact fun _ h => h
        · exact (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) stageRank).transitive α hαθ
        · exact (hnot hθα).elim
      exact hxNot (ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank stageRank hαθ x hxX)
    refine Or.inr ⟨i, ρ, x, hiA, hiρe, hixf', hxNot, ?_, hxX, hθα⟩
    exact fun j σ y hjA hjσ hσρ hjy =>
      earlier j σ y hjA hjσ hσρ ((hg.2 j y).mpr ⟨hjA, hjy⟩)

/-- If the common fixed source segment is no taller than the proposed
ordinal stage, the first low-row crossing is impossible.  This is derived
from the actual comparison and the row exchange; no pointwise low-value bound
is assumed. -/
theoremₛ js_cover_common_critical_low_row_no_crossing_of_source_rank_le_stage_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' δ α η LowImage θ : M.Domain}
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
    (stageRank : V_d (kp_pair_l (ZF.modelsKP Z)) θ LowImage)
    (hαθ : M.MemberSubset α θ)
    (graphImage : Rd_entry_d f f' π) :
    ∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x LowImage := by
  have fnF := hf.at_l Z.1 hD
  have hXOwner : M.mem X OwnerX :=
    ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank ownerRank sourceBelow
  have shift := js_cover_common_critical_shift_function_graph_image_l Z owner
    targetTransitive ownerModel targetModel compare critical κBelowHigh source hXOwner
    hnω hD hf hf' graphImage
  have sourceFixed := js_cover_common_critical_ordinal_stage_fixed_l Z owner
    targetTransitive ownerModel targetModel compare critical ownerRank ownerLimit
    targetOwnerRank targetOwnerLimit sourceRank sourceBelow sourceBelowTargetOwner
    (critical.ordinal.transitive κ κBelowHigh α sourceBelowCritical)
  have stageContainsSource : M.MemberSubset X LowImage :=
    ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank stageRank hαθ
  intro i x hiA hixf'
  obtain_dep ⟨x₀, hx₀π, hix₀⟩ := shift.backward i x (hAD i hiA) hixf'
  have hx₀X : M.mem x₀ X := (fnF.bound_l hix₀).2
  have hxx₀ : x = x₀ :=
    compare.1.1.1.2 x₀ x x₀ hx₀π (sourceFixed.2.2.2.2 x₀ hx₀X)
  exact stageContainsSource x (hxx₀ ▸ hx₀X)

/-- Consume the least crossing row on the same original comparison graph.
The row is read back through the source-owned original restriction, the two
native row graphs, and the source-owned range bijection.  The published
bounded-low graph-code consumer is invoked on those actual graphs.  The
crossing target value is proved source-owned from the bounded original
comparison graph; the whole target carrier is not an input. -/
theoremₛ js_cover_common_critical_low_row_first_crossing_original_provenance_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' δ α η LowImage θ C e i ρ x : M.Domain}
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
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP Z)) α X)
    (sourceBelow : M.mem α δ)
    (sourceBelowCritical : M.mem α κ)
    (sourceBelowTargetOwner : M.mem α η)
    (stageRank : V_d (kp_pair_l (ZF.modelsKP Z)) θ LowImage)
    (hθα : M.mem θ α)
    (hxX : M.mem x X)
    (hC : M.mem C OwnerX)
    (graphBound : ∀ p, M.mem p π →
      ∃ u, M.mem u C ∧ ∃ v, M.mem v C ∧ KPair_d M p u v)
    (hiA : M.mem i A)
    (hiρe : Rd_entry_d i ρ e)
    (hixf' : Rd_entry_d i x f')
    (hxNot : ¬ M.mem x LowImage)
    (earlier : ∀ j τ y,
      M.mem j A →
      Rd_entry_d j τ e →
      M.mem τ ρ →
      Rd_entry_d j y f' →
      M.mem y LowImage)
    (graphImage : Rd_entry_d f f' π) :
    ∃ σ B B' g g' U V k x₀,
      M.mem i A ∧
      Rd_entry_d i ρ e ∧
      Rd_entry_d i x f' ∧
      ¬ M.mem x LowImage ∧
      (∀ j τ y,
        M.mem j A →
        Rd_entry_d j τ e →
        M.mem τ ρ →
        Rd_entry_d j y f' →
        M.mem y LowImage) ∧
      M.mem σ OwnerX ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X ∧
      M.mem B X ∧ M.mem B' Y ∧
      M.mem g X ∧ M.mem g' Y ∧
      M.mem g OwnerX ∧ M.mem g' OwnerX ∧
      Fn0_d A B g ∧ Fn0_d A B' g' ∧
      (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
      (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
      M.mem U OwnerX ∧ M.mem V OwnerX ∧ M.mem k OwnerX ∧
      Fn0_d U V k ∧
      (∀ x, M.mem x U ↔ ∃ i, M.mem i A ∧ Rd_entry_d i x g) ∧
      (∀ y, M.mem y V ↔ ∃ i, M.mem i A ∧ Rd_entry_d i y g') ∧
      (∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧
      M.mem θ α ∧ M.mem α κ ∧ M.mem X OwnerY ∧
      M.MemberSubset LowImage X ∧ M.mem x X ∧
      M.mem x₀ X ∧
      Rd_entry_d i x₀ g ∧ Rd_entry_d i x g' ∧
      Rd_entry_d x₀ x σ ∧ Rd_entry_d x₀ x π ∧ Rd_entry_d x₀ x k ∧
      (∀ y, Rd_entry_d x₀ y π ↔ Rd_entry_d i y g') ∧
      M.mem x OwnerX := by
  have hXOwner : M.mem X OwnerX :=
    ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank ownerRank sourceBelow
  have hπOwner : M.mem π OwnerX :=
    v_relation_mem_l (kp_pair_l (ZF.modelsKP Z)) ownerRank ownerLimit hC graphBound
  obtain_dep ⟨_ownerCode, nativeOwnerModel⟩ := owner.code
  have smallω : Rf_small_d (kp_pair_l (ZF.modelsKP Z)) OwnerX OwnerR ω :=
    owner.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP Z)) nativeOwnerModel owner.omega_mem owner.below
  obtain_dep ⟨_Ksep, separationSource⟩ :=
    owner.rebase_l owner.omega_mem (fun _ h => h) smallω
  obtain_dep ⟨_sepCode, sepModel⟩ := separationSource.code
  obtain_dep ⟨σ, hσOwner, hσπ, _lowRow, B, B', g, g', hBX, hB'Y,
    hgX, hg'Y, hgFn, hg'Fn, hgRead, hg'Read, sourceRead, targetRead,
    exactRelation, _targetUnique⟩ :=
    js_cover_common_critical_original_copy_native_restriction_graph_l Z owner
      targetTransitive ownerModel targetModel compare critical κBelowHigh source target
      hXOwner hnω hD hf hf' hfX hf'Y hAX hAY hAD separationSource hπOwner hXOwner
      graphImage
  have hAOwner : M.mem A OwnerX := owner.transitive X hXOwner A hAX
  have hgOwner : M.mem g OwnerX := owner.transitive X hXOwner g hgX
  obtain_dep ⟨C', hC', hXC', hCC'⟩ :=
    v_joint_bound_l (kp_pair_l (ZF.modelsKP Z)) ownerRank hXOwner hC
  have graphBound' : ∀ p, M.mem p π →
      ∃ u, M.mem u C' ∧ ∃ v, M.mem v C' ∧ KPair_d M p u v := by
    intro p hp
    obtain_dep ⟨u, hu, v, hv, hpair⟩ := graphBound p hp
    exact ⟨u, hCC' u hu, v, hCC' v hv, hpair⟩
  have hg'Owner : M.mem g' OwnerX := by
    apply v_relation_mem_l (kp_pair_l (ZF.modelsKP Z)) ownerRank ownerLimit hC'
    intro p hp
    obtain_dep ⟨j, hjA, y, _hy, hpair⟩ := hg'Fn.1 p hp
    have hig'y : Rd_entry_d j y g' := ⟨p, hpair, hp⟩
    obtain_dep ⟨x₀, hig, hx₀y⟩ := targetRead j y hjA hig'y
    have hx₀B : M.mem x₀ B := (hgFn.bound_l hig).2
    obtain_dep ⟨q, hqPair, hqπ⟩ := hx₀y
    obtain_dep ⟨u, _hu, v, hv, hqBound⟩ := graphBound' q hqπ
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hqPair hqBound
    exact ⟨j, hXC' j (source.transitive A hAX j hjA), y, hv, hpair⟩
  obtain_dep ⟨P, hP, coords⟩ :=
    (separationSource.algebra_l (ZF.modelsKP Z)).envelope_l hgOwner
  let φU : UnarySchema 3 := {
    code := closedₛ (Formula.existsMem (.bound 3)
      (.conj (.mem .newest (.bound 2))
        (rd_entry0_m .newest (.bound 1) (.bound 3)))) }
  let ρU : Env M 3 :=
    ⟨Fin.cases A (Fin.cases g (fun _ => P)), fun _ => P⟩
  have hφU : Formula.IsDelta0 φU.code.erase := by
    simp only [schema_read, φU]
    exact .existsMem _ (.conj (.mem _ _) (rd_entry0_delta_l ..))
  have readU (x : M.Domain) : φU.denote ρU x ↔
      ∃ i, M.mem i A ∧ Rd_entry_d i x g := by
    simp only [φU, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    exact ⟨fun ⟨i, _hiP, hiA, hix⟩ => ⟨i, hiA, hix⟩,
      fun ⟨i, hiA, hix⟩ => ⟨i, (coords i x hix).1, hiA, hix⟩⟩
  obtain_dep ⟨U, hUOwner, hU⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z separationSource.omega separationSource.transitive
      sepModel separationSource.theory φU hφU ρU
      (Fin.cases hAOwner (Fin.cases hgOwner (fun _ => hP))) hP
  have uRead (x : M.Domain) : M.mem x U ↔
      ∃ i, M.mem i A ∧ Rd_entry_d i x g := by
    exact (hU x).trans
      ⟨fun h => (readU x).mp h.2, fun h => by
        obtain_dep ⟨i, hi, hix⟩ := h
        exact ⟨(coords i x hix).2, (readU x).mpr ⟨i, hi, hix⟩⟩⟩
  have hxInX {x : M.Domain} (hx : M.mem x U) : M.mem x X := by
    obtain_dep ⟨i, _hi, hix⟩ := (uRead x).mp hx
    exact source.transitive B hBX x ((hgFn.bound_l hix).2)
  obtain_dep ⟨P', hP', coords'⟩ :=
    (separationSource.algebra_l (ZF.modelsKP Z)).envelope_l hg'Owner
  let φV : UnarySchema 3 := {
    code := closedₛ (Formula.existsMem (.bound 3)
      (.conj (.mem .newest (.bound 2))
        (rd_entry0_m .newest (.bound 1) (.bound 3)))) }
  let ρV : Env M 3 :=
    ⟨Fin.cases A (Fin.cases g' (fun _ => P')), fun _ => P'⟩
  have hφV : Formula.IsDelta0 φV.code.erase := by
    simp only [schema_read, φV]
    exact .existsMem _ (.conj (.mem _ _) (rd_entry0_delta_l ..))
  have readV (y : M.Domain) : φV.denote ρV y ↔
      ∃ i, M.mem i A ∧ Rd_entry_d i y g' := by
    simp only [φV, schema_eval, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1]
    exact ⟨fun ⟨i, _hiP, hiA, hiy⟩ => ⟨i, hiA, hiy⟩,
      fun ⟨i, hiA, hiy⟩ => ⟨i, (coords' i y hiy).1, hiA, hiy⟩⟩
  obtain_dep ⟨V, hVOwner, hV⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z separationSource.omega separationSource.transitive
      sepModel separationSource.theory φV hφV ρV
      (Fin.cases hAOwner (Fin.cases hg'Owner (fun _ => hP'))) hP'
  have vRead (y : M.Domain) : M.mem y V ↔
      ∃ i, M.mem i A ∧ Rd_entry_d i y g' := by
    exact (hV y).trans
      ⟨fun h => (readV y).mp h.2, fun h => by
        obtain_dep ⟨i, hi, hiy⟩ := h
        exact ⟨(coords' i y hiy).2, (readV y).mpr ⟨i, hi, hiy⟩⟩⟩
  let φK : BinarySchema 3 := {
    code := closedₛ (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  let ρK : Env M 3 :=
    ⟨Fin.cases σ (Fin.cases U (fun _ => V)), fun _ => V⟩
  have hφK : Formula.IsDelta0 φK.code.erase := by
    simp only [schema_read, φK]
    exact rd_entry0_delta_l ..
  have readK (x y : M.Domain) : φK.denote ρK x y ↔ Rd_entry_d x y σ := by
    simp only [φK, schema_eval, rd_entry0_sat_l Z.1] <;> rfl
  have totalK : ∀ x, M.mem x U →
      ∃ y, M.mem y V ∧ φK.denote ρK x y := by
    intro x hx
    obtain_dep ⟨i, hi, hix⟩ := (uRead x).mp hx
    obtain_dep ⟨y, hiy, hxy⟩ := sourceRead i x hi hix
    have hxX : M.mem x X := hxInX hx
    have hxyσ : Rd_entry_d x y σ := (hσπ.2 x y).mpr ⟨hxX, hxy⟩
    exact ⟨y, (vRead y).mpr ⟨i, hi, hiy⟩, (readK x y).mpr hxyσ⟩
  obtain_dep ⟨k, hkOwner, hkFn, hkChoose⟩ :=
    sc_uniform_source_l Z separationSource.omega separationSource.transitive
      sepModel separationSource.theory φK hφK ρK
      (Fin.cases hσOwner (Fin.cases hUOwner (fun _ => hVOwner))) hUOwner hVOwner totalK
  have kRead (x y : M.Domain) : Rd_entry_d x y k ↔
      M.mem x U ∧ Rd_entry_d x y π := by
    constructor
    · intro hkxy
      have hxU : M.mem x U := (hkFn.bound_l hkxy).1
      have hxX : M.mem x X := hxInX hxU
      have hσxy : Rd_entry_d x y σ := (readK x y).mp (hkChoose x y hkxy)
      exact ⟨hxU, ((hσπ.2 x y).mp hσxy).2⟩
    · rintro ⟨hxU, hxπy⟩
      obtain_dep ⟨y', _hy', hkxy'⟩ := hkFn.2.1 x hxU
      have hxX : M.mem x X := hxInX hxU
      have hσxy' : Rd_entry_d x y' σ := (readK x y').mp (hkChoose x y' hkxy')
      have hxπy' : Rd_entry_d x y' π := ((hσπ.2 x y').mp hσxy').2
      have same : y' = y := compare.1.1.1.2 x y' y hxπy' hxπy
      exact same ▸ hkxy'
  obtain_dep ⟨kBij, _forward, backward⟩ :=
    js_cover_common_critical_bounded_low_comparison_code_consumer_l Z compare hkFn
      uRead vRead kRead
      (fun j x₀ hjA hig => sourceRead j x₀ hjA hig)
      (fun j y hjA hig' => targetRead j y hjA hig')
  have hig' : Rd_entry_d i x g' := (hg'Read i x).mpr ⟨hiA, hixf'⟩
  obtain_dep ⟨x₀, hig, hkxy⟩ := backward i x hiA hig'
  have hx₀X : M.mem x₀ X := source.transitive B hBX x₀ ((hgFn.bound_l hig).2)
  have hπxy : Rd_entry_d x₀ x π := ((kRead x₀ x).mp hkxy).2
  have hσxy : Rd_entry_d x₀ x σ := (hσπ.2 x₀ x).mpr ⟨hx₀X, hπxy⟩
  have hxOwner : M.mem x OwnerX := by
    obtain_dep ⟨p, hpPair, hpπ⟩ := hπxy
    obtain_dep ⟨u, _hu, v, hv, hpBound⟩ := graphBound p hpπ
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hpPair hpBound
    exact owner.transitive C hC x hv
  have hXOwnerY : M.mem X OwnerY :=
    ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z sourceRank targetOwnerRank sourceBelowTargetOwner
  have hLowSubsetX : M.MemberSubset LowImage X :=
    ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z stageRank sourceRank ((v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) sourceRank).transitive θ hθα)
  exact ⟨σ, B, B', g, g', U, V, k, x₀,
    hiA, hiρe, hixf', hxNot, earlier,
    hσOwner, hσπ, hBX, hB'Y, hgX, hg'Y, hgOwner, hg'Owner,
    hgFn, hg'Fn, hgRead, hg'Read,
    hUOwner, hVOwner, hkOwner, hkFn, uRead, vRead, kRead, kBij,
    hθα, sourceBelowCritical, hXOwnerY, hLowSubsetX, hxX,
    hx₀X, hig, hig', hσxy, hπxy, hkxy,
    (fun y => exactRelation i x₀ y hiA hig), hxOwner⟩

/-- End-to-end consumer of the original-stage decision.  The no-crossing
branch is the current envelope case.  The crossing branch is sent directly to
the original-provenance theorem, which in turn invokes the published graph
code consumer. -/
theoremₛ js_cover_common_critical_low_row_original_stage_end_to_end_l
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
      ∃ σ B B' g g' U V k x₀,
        M.mem σ OwnerX ∧
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X ∧
        M.mem B X ∧ M.mem B' Y ∧
        M.mem g X ∧ M.mem g' Y ∧
        M.mem g OwnerX ∧ M.mem g' OwnerX ∧
        Fn0_d A B g ∧ Fn0_d A B' g' ∧
        (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
        (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
        M.mem U OwnerX ∧ M.mem V OwnerX ∧ M.mem k OwnerX ∧
        Fn0_d U V k ∧
        (∀ x, M.mem x U ↔ ∃ i, M.mem i A ∧ Rd_entry_d i x g) ∧
        (∀ y, M.mem y V ↔ ∃ i, M.mem i A ∧ Rd_entry_d i y g') ∧
        (∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π) ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧
        M.mem θ α ∧ M.mem α κ ∧ M.mem X OwnerY ∧
        M.MemberSubset LowImage X ∧
        (∃ i ρ x,
          M.mem i A ∧
          Rd_entry_d i ρ e ∧
          Rd_entry_d i x f' ∧
          ¬ M.mem x LowImage ∧
          (∀ j τ y,
            M.mem j A →
            Rd_entry_d j τ e →
            M.mem τ ρ →
            Rd_entry_d j y f' →
            M.mem y LowImage) ∧
          M.mem x X ∧
          M.mem x₀ X ∧
          Rd_entry_d i x₀ g ∧ Rd_entry_d i x g' ∧
          Rd_entry_d x₀ x σ ∧ Rd_entry_d x₀ x π ∧ Rd_entry_d x₀ x k ∧
          (∀ y, Rd_entry_d x₀ y π ↔ Rd_entry_d i y g') ∧
          M.mem x OwnerX) := by
  rcases js_cover_common_critical_low_row_original_stage_decision_l Z owner
      targetTransitive ownerModel targetModel compare critical κBelowHigh source target
      hnω hD hf hf' hfX hf'Y hAX hAY hAD ownerRank ownerLimit targetOwnerRank
      targetOwnerLimit sourceRank sourceBelow sourceBelowTargetOwner sourceBelowCritical
      targetRank stageRank stageBelowTarget stageBelowCritical heY hboundY rowCode
      graphImage with hNoCross | hCross
  · exact Or.inl hNoCross
  · obtain_dep ⟨i, ρ, x, hiA, hiρe, hixf', hxNot, earlier, hxX, hθα⟩ := hCross
    obtain_dep ⟨σ, B, B', g, g', U, V, k, x₀,
      _hiA, _hiρe, _hixf', _hxNot, _earlier,
      hσOwner, hσπ, hBX, hB'Y, hgX, hg'Y, hgOwner, hg'Owner,
      hgFn, hg'Fn, hgRead, hg'Read,
      hUOwner, hVOwner, hkOwner, hkFn, uRead, vRead, kRead, kBij,
      hθα', _sourceBelowCritical, hXOwnerY, hLowSubsetX, _hxX,
      hx₀X, hig, hig', hσxy, hπxy, hkxy, exchange, hxOwner⟩ :=
      js_cover_common_critical_low_row_first_crossing_original_provenance_l Z owner
        targetTransitive ownerModel targetModel compare critical κBelowHigh source target
        hnω hD hf hf' hfX hf'Y hAX hAY hAD ownerRank ownerLimit targetOwnerRank
        sourceRank sourceBelow sourceBelowCritical sourceBelowTargetOwner stageRank hθα hxX
        hC graphBound hiA hiρe hixf' hxNot earlier graphImage
    exact Or.inr ⟨σ, B, B', g, g', U, V, k, x₀,
      hσOwner, hσπ, hBX, hB'Y, hgX, hg'Y, hgOwner, hg'Owner,
      hgFn, hg'Fn, hgRead, hg'Read,
      hUOwner, hVOwner, hkOwner, hkFn, uRead, vRead, kRead, kBij,
      hθα', sourceBelowCritical, hXOwnerY, hLowSubsetX,
      ⟨i, ρ, x, hiA, hiρe, hixf', hxNot, earlier, hxX,
        hx₀X, hig, hig', hσxy, hπxy, hkxy, exchange, hxOwner⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
