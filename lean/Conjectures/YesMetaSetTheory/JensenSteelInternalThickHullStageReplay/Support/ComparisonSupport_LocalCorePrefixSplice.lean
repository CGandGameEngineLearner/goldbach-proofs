import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_LocalCoreTerminalCriticalBridge
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroArchiveRows.Support.ComparisonSupport_CoverWeaselDefinability

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-!
This draft isolates the part of the local-core argument that can be used before
the global class `K` is available.  A initialSegment set is specified extensionally by
the already exposed `Js_weasel_def_at_d` predicate.  The bridge record is the
exact four-field payload returned by the Round 41 terminal-critical theorem.
-/

structure Js_local_core_prefix_spec_d
    (ω X T K U P : M.Domain) : Prop where
  member_iff : ∀ x, M.mem x P ↔ Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U x

structure Js_local_core_prefix_bridge_d
    (ν μ μ' π Wbar : M.Domain)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar)
    (μWbar : M.mem μ Wbar) : Prop where
  reflected_cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ'
  reflected_pointwise :
    ∀ y, M.mem y μ' → ∃ x z, M.mem x μ ∧ Rd_entry_d x z π ∧ M.mem y z
  reflected_sequences :
    ∃ s t, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s ν μ ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν μ' ∧ Rd_entry_d s t π ∧
      ∀ i y, Rd_entry_d i y t ↔
        ∃ x, Rd_entry_d i x s ∧ Rd_entry_d x y π
  measurable_excluded :
    ¬ Measurable_d (rt_pair_l tbar ⟨⟨μ, μWbar⟩⟩ Z.1 abar.pair)
      ⟨μ, μWbar⟩

/-- Extensional uniqueness of the local definability initialSegment. -/
theoremₛ js_local_core_prefix_unique_l
    {ω X T K U P Q : M.Domain}
    (p : Js_local_core_prefix_spec_d Z ω X T K U P)
    (q : Js_local_core_prefix_spec_d Z ω X T K U Q) :
    P = Q := by
  exact Z.1.eq_of_same_members P Q (fun x =>
    (p.member_iff x).trans (q.member_iff x).symm)

/-- Package local initialSegment uniqueness with the already established reflection
    bridge.  This is the small theorem used by a later class-assembly layer. -/
theoremₛ js_local_core_prefix_splice_unique_l
    {ω X T K U P Q ν μ μ' π Wbar : M.Domain}
    (p : Js_local_core_prefix_spec_d Z ω X T K U P)
    (q : Js_local_core_prefix_spec_d Z ω X T K U Q)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar)
    (μWbar : M.mem μ Wbar)
    (bridge : Js_local_core_prefix_bridge_d Z ν μ μ' π Wbar tbar abar μWbar) :
    P = Q := by
  exact js_local_core_prefix_unique_l Z p q

/-- Package the exact conjunction produced by the Round 41 reflected pullback
    theorem into a named local-core bridge. -/
theoremₛ js_local_core_prefix_bridge_pack_l
    {ν μ μ' π Wbar : M.Domain}
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar)
    (μWbar : M.mem μ Wbar)
    (raw : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ' ∧
      (∀ y, M.mem y μ' → ∃ x z, M.mem x μ ∧ Rd_entry_d x z π ∧ M.mem y z) ∧
      (∃ s t, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s ν μ ∧
        M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν μ' ∧ Rd_entry_d s t π ∧
        ∀ i y, Rd_entry_d i y t ↔
          ∃ x, Rd_entry_d i x s ∧ Rd_entry_d x y π) ∧
      ¬ Measurable_d (rt_pair_l tbar ⟨⟨μ, μWbar⟩⟩ Z.1 abar.pair)
        ⟨μ, μWbar⟩) :
    Js_local_core_prefix_bridge_d Z ν μ μ' π Wbar tbar abar μWbar := by
  exact ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩

/-- Direct adapter from the Round 41 terminal-critical bridge.  The resulting
    record is the producer consumed by the initialSegment splicing theorem below. -/
theoremₛ js_local_core_prefix_bridge_from_terminal_l
    {ω zero one β T Q G E A Degrees N L D α t f c W R d Y S μ μImage
      η₀ ν Wbar N₀ V₀ A₀ B₀ π H κ κ' μ' cut' : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d Z ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) v)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α) (afterRoots : M.mem one t)
    (terminal : It_map_d G zero t f)
    (rootRow : Rd_entry_d zero c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R)
    (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ty : M.TransitiveSet Y)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f μ μImage)
    (initialImage : Rd_entry_d η₀ μ f)
    (initialCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η₀)
    (iterationContinuous : ∀ y, M.mem y μ →
      ∃ x z, M.mem x η₀ ∧ Rd_entry_d x z f ∧ M.mem y z)
    (tN₀ : M.TransitiveSet N₀) (tV₀ : M.TransitiveSet V₀)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N₀ A₀ V₀ B₀ π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N₀ π κ κ')
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (contains : ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H)
    (closed : Ec_closed_d ν H) (tbar : M.TransitiveSet Wbar)
    (abar : Sc_algebra_d Wbar) (aw : Sc_algebra_d W)
    (weaselImage : Rd_entry_d Wbar W π)
    (reflectionImage : Rd_entry_d μ μ' π)
    (cutImage : Rd_entry_d α cut' π) (μWbar : M.mem μ Wbar)
    (stable : ∀ ρ (ρW : M.mem ρ W), M.mem ρ cut' →
      M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν ρ →
      ¬ Measurable_d (rt_pair_l tw ⟨⟨ρ, ρW⟩⟩ Z.1 aw.pair) ⟨ρ, ρW⟩) :
    Js_local_core_prefix_bridge_d Z ν μ μ' π Wbar tbar abar μWbar := by
  obtain ⟨reflectedCf, pointwise, sequences, excluded⟩ :=
    js_local_core_weasel_terminal_reflected_pullback_l Z tree maps steps limits
      sources literal empty second first exchange oα afterRoots terminal rootRow
      root tw tipRow target ty terminalCritical initialImage initialCf
      iterationContinuous tN₀ tV₀ emb crit hull contains closed tbar abar aw
      weaselImage reflectionImage cutImage μWbar stable
  exact ⟨reflectedCf, pointwise, sequences, excluded⟩

/-- Local splicing at one reflected point.  The transport premise is exactly
    the conclusion type of `js_weasel_def_iteration_image_l`, so callers can
    supply that theorem without exposing any class-level `K` construction. -/
theoremₛ js_local_core_prefix_splice_member_l
    {ω X Y T K K' U V P Q ν μ μ' π Wbar : M.Domain}
    (source : Js_local_core_prefix_spec_d Z ω X T K U P)
    (target : Js_local_core_prefix_spec_d Z ω Y T K' V Q)
    (point : M.mem μ P)
    (transport :
      Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U μ →
        Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' V μ')
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar)
    (μWbar : M.mem μ Wbar)
    (bridge : Js_local_core_prefix_bridge_d Z ν μ μ' π Wbar tbar abar μWbar) :
    M.mem μ' Q := by
  have sourceDef : Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U μ :=
    (source.member_iff μ).mp point
  have targetDef : Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' V μ' := transport sourceDef
  exact (target.member_iff μ').mpr targetDef

/-- Same splicing theorem with the transport supplied by the actual weasel
    iteration-image theorem.  This is the intended concrete caller shape. -/
theoremₛ js_local_core_prefix_splice_iteration_l
    {ω c d R S e X Y U V T D F K D' K' μ μ' P Q ν π Wbar : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (pointMap : M.PairMember (kp_pair_l (ZF.modelsKP Z)) μ μ' e)
    (sourceSeeds : ∀ A, M.mem A U → M.MemberSubset A X)
    (refineSeed : ∀ B, M.mem B V →
      ∃ A B', M.mem A U ∧ M.MemberSubset B' B ∧
        Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B')
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e)
    (source : Js_local_core_prefix_spec_d Z ω X T K U P)
    (target : Js_local_core_prefix_spec_d Z ω Y T K' V Q)
    (point : M.mem μ P)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar)
    (μWbar : M.mem μ Wbar)
    (bridge : Js_local_core_prefix_bridge_d Z ν μ μ' π Wbar tbar abar μWbar) :
    M.mem μ' Q := by
  have sourceDef : Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U μ :=
    (source.member_iff μ).mp point
  have targetDef := js_weasel_def_iteration_image_l Z hω tX sourceModel targetModel
    arrow pointMap sourceSeeds refineSeed sourceGraph targetGraph tuples tableDomain
    rows sourceDef
  exact js_local_core_prefix_splice_member_l Z source target point
    (fun _ => targetDef) tbar abar μWbar bridge

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
