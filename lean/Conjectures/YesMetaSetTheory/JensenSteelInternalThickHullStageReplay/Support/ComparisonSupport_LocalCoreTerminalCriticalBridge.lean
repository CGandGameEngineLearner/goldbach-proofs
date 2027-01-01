import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreTerminalCritical.LocalCoreFirstCritical
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonRightFirstMovement
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoverReflectedCofinalityPullback

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A supplied terminal critical point agrees with the one selected from the
    old-root terminal map and is consumed by the first-movement payload
    theorem on the same branch. -/
theoremₛ js_local_core_weasel_terminal_payload_at_l
    {ω zero one β T Q G E A Degrees N L D α t f c W R d Y S μ μImage : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d Z ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) v)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α) (afterRoots : M.mem one t) (terminal : It_map_d G zero t f)
    (rootRow : Rd_entry_d zero c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f μ μImage) :
    ∃ s i p e g ℓ F K₀ b V U y,
      Js_cover_branch_start_d one β T G E zero t s i p e g ∧
      M.mem μ α ∧
      It_payload_d p μ ℓ F ∧ M.mem μ ℓ ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ W R ∧
      Rd_entry_d s b Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) b V U ∧ M.TransitiveSet V ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ ℓ F c b e ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e μ y := by
  obtain_dep ⟨s, i, p, e, g, κ, ℓ₀, F₀, κ', crit, critImage,
      start, originalPayload, κBelow, originalCritical, critLe, critBelow, oldTerminalCritical⟩ :=
    js_local_core_weasel_terminal_critical_l Z tree maps steps sources literal empty second
      first exchange oα afterRoots terminal rootRow root tipRow target ty
  have last := maps.typed zero t f c W R d Y S terminal rootRow tipRow root.1 target.1
  have same : crit = μ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oldTerminalCritical.ordinal terminalCritical.ordinal with
      eq | critBelowμ | μBelowCrit
    · exact eq
    · have fixed := terminalCritical.fixed crit critBelowμ
      have imageEq := last.1.1.1.2 crit critImage crit oldTerminalCritical.image fixed
      exact (oldTerminalCritical.moved imageEq.symm).elim
    · have fixed := oldTerminalCritical.fixed μ μBelowCrit
      have imageEq := last.1.1.1.2 μ μImage μ terminalCritical.image fixed
      exact (terminalCritical.moved imageEq.symm).elim
  have below : M.mem μ α :=
    Eq.mp (congrArg (fun x => M.mem x α) same) critBelow
  obtain_dep ⟨ℓ, F, K₀, b, V, U, y, payload, critℓ, source, stageRow, stageModel,
      tV, ultra, firstCritical⟩ :=
    Js_cover_branch_start_d.payload_at_terminal_critical_l Z start tree maps steps limits
      sources literal (Or.inl second.predecessor_mem) terminal rootRow root tw tipRow target ty
      terminalCritical first exchange below
  exact ⟨s, i, p, e, g, ℓ, F, K₀, b, V, U, y,
    start, below, payload, critℓ, source, stageRow, stageModel, tV, ultra, firstCritical⟩

/-- The first-movement bridge supplies the exchange-cut membership consumed by
    reflected cofinality pullback along the old-root terminal map. -/
theoremₛ js_local_core_weasel_terminal_reflected_pullback_l
    {ω zero one β T Q G E A Degrees N L D α t f c W R d Y S μ μImage
      η₀ ν Wbar N₀ V₀ A₀ B₀ π H κ κ' μ' cut' : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d Z ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) v)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α) (afterRoots : M.mem one t) (terminal : It_map_d G zero t f)
    (rootRow : Rd_entry_d zero c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f μ μImage)
    (initialImage : Rd_entry_d η₀ μ f) (initialCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η₀)
    (iterationContinuous : ∀ y, M.mem y μ →
      ∃ x z, M.mem x η₀ ∧ Rd_entry_d x z f ∧ M.mem y z)
    (tN₀ : M.TransitiveSet N₀) (tV₀ : M.TransitiveSet V₀)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N₀ A₀ V₀ B₀ π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N₀ π κ κ')
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (contains : ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H) (closed : Ec_closed_d ν H)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (aw : Sc_algebra_d W)
    (weaselImage : Rd_entry_d Wbar W π) (reflectionImage : Rd_entry_d μ μ' π)
    (cutImage : Rd_entry_d α cut' π) (μWbar : M.mem μ Wbar)
    (stable : ∀ ρ (ρW : M.mem ρ W), M.mem ρ cut' → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν ρ →
      ¬ Measurable_d (rt_pair_l tw ⟨⟨ρ, ρW⟩⟩ Z.1 aw.pair) ⟨ρ, ρW⟩) :
    M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ' ∧
      (∀ y, M.mem y μ' → ∃ x z, M.mem x μ ∧ Rd_entry_d x z π ∧ M.mem y z) ∧
      (∃ s t, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s ν μ ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν μ' ∧
        Rd_entry_d s t π ∧
        ∀ i y, Rd_entry_d i y t ↔ ∃ x, Rd_entry_d i x s ∧ Rd_entry_d x y π) ∧
      ¬ Measurable_d (rt_pair_l tbar ⟨⟨μ, μWbar⟩⟩ Z.1 abar.pair) ⟨μ, μWbar⟩ := by
  obtain_dep ⟨s, i, p, e, g, ℓ, F, K₀, b, V, U, y,
      start, below, payload, critℓ, source, stageRow, stageModel, stageTransitive,
      ultra, firstCritical⟩ :=
    js_local_core_weasel_terminal_payload_at_l Z tree maps steps limits sources literal
      empty second first exchange oα afterRoots terminal rootRow root tw tipRow target ty
      terminalCritical
  have iteration := maps.typed zero t f c W R d Y S terminal rootRow tipRow root.1 target.1
  exact js_cover_reflected_cofinal_pullback_measurable_excluded_l Z maps.omega tw ty
    root target iteration initialImage initialCf iterationContinuous tN₀ tV₀ emb crit hull
    contains closed tbar abar aw weaselImage reflectionImage cutImage below μWbar stable

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
