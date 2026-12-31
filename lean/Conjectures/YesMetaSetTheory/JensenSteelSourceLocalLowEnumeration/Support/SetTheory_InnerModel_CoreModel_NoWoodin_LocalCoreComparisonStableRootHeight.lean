import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootCofinalityStability


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

theoremₛ js_local_core_height_bound_from_two_root_source_l
    {ω Ω K μ τ α W R P S w p zero one β T Q G E Applied Degrees N L D H Seq : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) one β T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l ZC) ω one T Q G D)
    (ωΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Ω) (shortTree : M.mem β Ω)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d (ZFC.models_zf_l ZC) ω v)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c)
    (empty : ∀ i, ¬ M.mem i zero) (nextRoot : M.SuccessorOf one zero)
    (wRow : Rd_entry_d zero w Q) (pRow : Rd_entry_d one p Q)
    (wCode : KPair_d M w W R) (pCode : KPair_d M p P S)
    (exchange : Rd_entry_d zero α L) (ατ : α = τ ∨ M.mem α τ)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω K W R)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l ZC) W μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) τ μ)
    (height : Ra_height_d Ω W) (cardΩ : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Ω)
    (pTrans : M.TransitiveSet P)
    (smallP : ∃ ν, M.mem ν Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) P ν)
    (comparison : Js_phalanx_comparison_geometry_d (ZFC.models_zf_l ZC) ω one Q E L H)
    (first : Js_first_exchange_d T E N)
    (successorGeometry : ∀ {i s k c b d p Y S}, M.mem s β → M.mem one s →
      M.SuccessorOf s i → It_pred_d T k s → Rd_entry_d i c Q → Rd_entry_d k b Q →
      Rd_entry_d s d Q → Rd_entry_d i p E → Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y S →
      ∃ b₀ κ ℓ F degree P V X U O R B ix transitions rel q C W e A stage,
        Js_phalanx_successor_geometry_d (ZFC.models_zf_l ZC) ω Ω T Q G E Applied Degrees N L D
          i s k c b b₀ d p κ ℓ F degree P V X U O R Y B ix transitions rel q C W e A stage)
    (dropSteps : ∀ r, M.mem r D → ∃ i, M.SuccessorOf r i)
    (finiteDrops : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s →
      ∃ Δ, Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω Δ ∧
        ∀ h, M.mem h Δ ↔ M.mem h s ∧ Rd_entry_d h s T ∧ M.mem h D)
    (coverage : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (stabilityOnBoundedPrefix : ∀ {s}, M.mem s β → M.mem one s →
      (∀ h c X R, M.mem h s → Rd_entry_d h c Q → KPair_d M c X R → ¬ M.mem Ω X) →
      ∀ h, M.mem h s → Js_phalanx_sequence_stable_at_d (ZFC.models_zf_l ZC) ω Ω Q Seq h)
    (nonRootAbsorption : ∀ {s k c X R γ κ δ cut U}, M.mem s β → M.mem one s →
      k ≠ zero → M.mem k s → Rd_entry_d k c Q → KPair_d M c X R →
      Ra_height_d Ω X → Js_phalanx_largest_cardinal_d (ZFC.models_zf_l ZC) X γ →
      Js_internal_cofinality_d X κ γ → Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) X κ δ →
      Rd_entry_d k cut L → (δ = cut ∨ M.mem δ cut) →
      Js_phalanx_normal_measure_d X κ U →
      ∃ A ν row ℓ F H, Rd_entry_d k A Seq ∧ M.mem row A ∧
        Rd_triple_d row ν κ F ∧ Em_source_d ω κ ℓ X F ∧
        Js_owner_measure_d (ZFC.models_zf_l ZC) ω X κ ℓ F H U) :
    ∀ i c X R, Rd_entry_d i c Q → KPair_d M c X R → ¬ M.mem Ω X := by
  obtain ⟨rootsHeight, rootsMeasure⟩ :=
    js_local_core_phalanx_root_inputs_l (ZFC.models_zf_l ZC) tree empty nextRoot wRow pRow
      wCode pCode exchange ατ source largest ambient height cardΩ pTrans smallP
  exact js_phalanx_height_bound_from_root_sequence_stability_l ZC
    (tree := tree) (maps := maps) (ωΩ := ωΩ) (regular := regular)
    (shortTree := shortTree) (sources := sources) (literal := literal)
    (rootsHeight := rootsHeight) (rootsMeasure := rootsMeasure)
    (wRow := wRow) (wCode := wCode) (wCut := exchange) (cutLe := ατ)
    (source := source) (wLargest := largest) (ambient := ambient)
    (comparison := comparison) (first := first)
    (successorGeometry := successorGeometry) (dropSteps := dropSteps)
    (finiteDrops := finiteDrops) (coverage := coverage)
    (sequenceMoves := sequenceMoves)
    (stabilityOnBoundedPrefix := stabilityOnBoundedPrefix)
    (absorption := nonRootAbsorption)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
