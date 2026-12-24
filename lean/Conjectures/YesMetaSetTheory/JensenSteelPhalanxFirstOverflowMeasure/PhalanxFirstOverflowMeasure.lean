import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxStabilityGeometry
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTailCone
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxSuccessorObstruction

/-! # 最小溢出节点的严格前缀测度

从原模型表分离第一个含背景序数 Ω 的载体，沿原树的后继和极限证明考察它。
在该节点的严格前缀内读取反证所需的原模型、交换点和同一测度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 最小溢出节点的实际前驱承载同一个测度。保留原拥有者的原扩张子、临界点
    分量的测度投影和较早前驱情况下的实际交换序数。 -/
noncomputable def Js_phalanx_prior_measure_d (ω Ω T Q E L s i : M.Domain) : Prop :=
  ∃ k b P V c O R γ p κ ℓ F H U,
    It_pred_d T k s ∧ Rd_entry_d k b Q ∧ KPair_d M b P V ∧
    Rd_entry_d i c Q ∧ KPair_d M c O R ∧ Rd_entry_d i p E ∧ It_payload_d p κ ℓ F ∧
    Ra_height_d Ω P ∧ Js_phalanx_largest_cardinal_d Z P γ ∧ Js_internal_cofinality_d P κ γ ∧
    Js_owner_measure_d Z ω O κ ℓ F H U ∧ Js_phalanx_normal_measure_d P κ U ∧
    (k = i ∨ (M.mem k i ∧ ∃ cut δ, Rd_entry_d k cut L ∧
      Js_internal_cardinal_successor_d Z P κ δ ∧ (δ = cut ∨ M.mem δ cut)))

private set_predicate Js_phalanx_first_high_d / js_phalanx_first_high_m (i Q Ω) in M :=
  ⟪∃ c X R, rd_entry0_sat_l(i, c, Q) ∧ KPair_d(c, X, R) ∧ Ω ∈ X⟫

variable (ZC : M.Models ZFC)

/-- 任何高度溢出迫使第一个溢出位于非根后继，其严格前缀含有高度为 Ω
    的原模型，该模型内部的一个正规测度正测量其最大基数的内部共尾数。
    若较早两行之间需要应用条款 (2)，从原截面与原首扩张子的长度回返测度。 -/
theoremₛ js_phalanx_first_overflow_has_prior_measure_l
    {ω Ω a α T Q G E Applied Degrees N L D H : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a α T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l ZC) ω a T Q G D)
    (ωΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Ω) (shortTree : M.mem α Ω)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d (ZFC.models_zf_l ZC) ω v)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c)
    (rootsHeight : ∀ i c X R, (M.mem i a ∨ i = a) → Rd_entry_d i c Q →
      KPair_d M c X R → ¬ M.mem Ω X)
    (rootsMeasure : ∀ {i j b d X R Y S γ κ δ cut U}, M.mem i j → (j = a ∨ M.mem j a) →
      Rd_entry_d i b Q → Rd_entry_d j d Q → KPair_d M b X R → KPair_d M d Y S →
      Ra_height_d Ω X → Js_phalanx_largest_cardinal_d (ZFC.models_zf_l ZC) X γ → Js_internal_cofinality_d X κ γ →
      Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) X κ δ → Rd_entry_d i cut L →
      (δ = cut ∨ M.mem δ cut) → ¬ Js_phalanx_normal_measure_d Y κ U)
    (comparison : Js_phalanx_comparison_geometry_d (ZFC.models_zf_l ZC) ω a Q E L H)
    (first : Js_first_exchange_d T E N)
    (successorGeometry : ∀ {i s k c b d p Y S}, M.mem s α → M.mem a s → M.SuccessorOf s i →
      It_pred_d T k s → Rd_entry_d i c Q → Rd_entry_d k b Q → Rd_entry_d s d Q →
      Rd_entry_d i p E → Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) d Y S →
      ∃ b₀ κ ℓ F degree P V X U O R B ix transitions rel q C W e A stage,
        Js_phalanx_successor_geometry_d (ZFC.models_zf_l ZC) ω Ω T Q G E Applied Degrees N L D i s k c b b₀ d p κ ℓ F
          degree P V X U O R Y B ix transitions rel q C W e A stage)
    (dropSteps : ∀ r, M.mem r D → ∃ i, M.SuccessorOf r i)
    (finiteDrops : ∀ s, M.mem s α → M.mem a s → M.IsLimitOrdinal s →
      ∃ Δ, Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω Δ ∧
        ∀ h, M.mem h Δ ↔ M.mem h s ∧ Rd_entry_d h s T ∧ M.mem h D)
    (coverage : ∀ s, M.mem s α → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (high : ∃ i c X R, Rd_entry_d i c Q ∧ KPair_d M c X R ∧ M.mem Ω X) :
    ∃ s i d Y S, M.mem s α ∧ M.mem a s ∧ M.SuccessorOf s i ∧
      Rd_entry_d s d Q ∧ KPair_d M d Y S ∧ M.mem Ω Y ∧
      (∀ h c X R, M.mem h s → Rd_entry_d h c Q → KPair_d M c X R → ¬ M.mem Ω X) ∧
      Js_phalanx_prior_measure_d (ZFC.models_zf_l ZC) ω Ω T Q E L s i := by
  obtain_dep ⟨j, c, X, R, row, tag, overflow⟩ := high
  obtainₛ A, read := ⟪s ∈ α | js_phalanx_first_high_sat_l(s, Q, Ω)⟫
  have inside t (ht : M.mem t A) := ((read t).mp ht).1
  have jA : M.mem j A := (read j).mpr ⟨(tree.model_domain j).mpr ⟨c, row⟩, c, X, R, row, tag, overflow⟩
  obtain_dep ⟨s, sA, least⟩ := tree.order.ordinal.wellOrder.least A inside ⟨j, jA⟩
  obtain_dep ⟨hs, d, Y, S, sd, tagY, ΩY⟩ := (read s).mp sA
  have os := tree.order.ordinal.mem hs
  have earlier h e P V (hh : M.mem h s) (he : Rd_entry_d h e Q) (hpair : KPair_d M e P V)
      (overflow : M.mem Ω P) : False := by
    have hα := tree.order.ordinal.transitive s hs h hh
    have hA := (read h).mpr ⟨hα, e, P, V, he, hpair, overflow⟩
    rcases least h hA with eq | sh
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) s (((ZFC.models_zf_l ZC).1.eq_of_same_members s h eq).symm ▸ hh)
    · exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) s (os.transitive h hh s sh)
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ZC)) os (tree.order.ordinal.mem tree.last_root)
    with eq | sa | as
  · exact (rootsHeight s d Y S (Or.inr eq) sd tagY ΩY).elim
  · exact (rootsHeight s d Y S (Or.inl sa) sd tagY ΩY).elim
  obtain_dep ⟨Y₀, S₀, target, ty⟩ := literal s d sd
  obtain ⟨eqY, eqS⟩ := kpair_injective_l M target.1.1 tagY
  subst Y₀ S₀
  rcases os.classify (ZFC.models_zf_l ZC).1 with empty | ⟨i, _, successor⟩ | limit
  · exact (empty a as).elim
  · refine ⟨s, i, d, Y, S, hs, as, successor, sd, tagY, ΩY, earlier, ?_⟩
    obtain_dep ⟨_, Q', _, _, _, _, _, _, _, k, c, b, d', p, _, cut, pred, owner, parent,
      targetRow, move, _, _, _⟩ := tree.successor_prefix_l (ZFC.models_zf_l ZC) hs as successor
    have same := tree.models.2 s d' d targetRow sd
    subst d'
    have originalOwner := ((cut.model i c).mp owner).2
    have originalParent := ((cut.model k b).mp parent).2
    obtain_dep ⟨b₀, κ, ℓ, F, degree, P, V, X, U, O, R, B, ix, transitions, rel, q, C, W, e, A, stage, g⟩ :=
      successorGeometry hs as successor pred originalOwner originalParent sd move target
    have prefixReturn : ∀ T' Q' G' E' A' K' N' L' D',
        Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s T' Q' G' E' A' K' N' L' D' →
        Js_phalanx_restriction_d s T Q G E Applied Degrees N L D T' Q' G' E' A' K' N' L' D' →
        ∀ γ cut δ U, M.mem k i → Rd_entry_d k b Q' → Rd_entry_d i c Q' → Rd_entry_d k cut L' →
          Ra_height_d Ω P → Js_phalanx_largest_cardinal_d (ZFC.models_zf_l ZC) P γ →
          Js_internal_cofinality_d P κ γ → Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) P κ δ →
          (δ = cut ∨ M.mem δ cut) → Js_phalanx_normal_measure_d O κ U →
          Js_phalanx_normal_measure_d P κ U := by
      intro T' Q' G' E' A' K' N' L' D' _ restriction γ cut δ U ki kb ic kc height largest cf next bound measure
      have kbOriginal := ((restriction.model k b).mp kb).2
      have icOriginal := ((restriction.model i c).mp ic).2
      have exchange := ((restriction.lambda k cut).mp kc).2
      apply Classical.byContradiction
      intro missing
      exact js_phalanx_prefix_stability_measure_l (ω := ω) (H := H) (ZFC.models_zf_l ZC) tree
        kbOriginal icOriginal g.predecessor.1.1 g.owner.1.1 exchange (Or.inr ki)
        height largest cf next bound (comparison.cut_ordinal k cut exchange) (fun _ _ _ => missing)
        (fun j d X R kj root jRow jCode hp lp co nc bd =>
          rootsMeasure kj root kbOriginal jRow g.predecessor.1.1 jCode hp lp co nc exchange bd)
        (fun d dRow => by
          obtain_dep ⟨X, R, model, _⟩ := literal a d dRow
          exact ⟨X, R, model.1.1⟩)
        (fun p ik op ex => comparison.local_section ki kbOriginal icOriginal
          g.predecessor.1.1 g.owner.1.1 next bound ik op ex)
        (fun d X R p ka row code op ex => comparison.first_section ki kbOriginal icOriginal
          g.predecessor.1.1 g.owner.1.1 next bound ka row code op ex)
        measure
    have obstruction :=
      js_phalanx_successor_overflow_self_measure_l (ZFC.models_zf_l ZC) maps.omega ωΩ regular tree hs as g.step sources
        g.owner g.owner_transitive g.predecessor g.applied_model target ty g.locality
        (fun h c X R hh hc mx => earlier h c X R hh hc mx.1.1) g.proper
        g.stage_ordinal g.predecessor_layer g.acceptable g.representatives g.quotient g.collapse
        g.target_bijection g.arrow g.powers g.classification first g.exchange_cardinality prefixReturn ΩY
    rcases obstruction with ⟨sameOwner, height, γ, H', U', largest, cf, measure⟩ |
        ⟨ki, height, γ, H', U', cut, δ, kc, largest, cf, ownerMeasure, next, bounded, measure⟩
    · exact ⟨i, c, O, R, c, O, R, γ, p, κ, ℓ, F, H', U', sameOwner ▸ pred,
        originalOwner, g.owner.1.1, originalOwner, g.owner.1.1, move, g.step.payload,
        height, largest, cf, measure, measure.2.2.2, Or.inl rfl⟩
    · exact ⟨k, b, P, V, c, O, R, γ, p, κ, ℓ, F, H', U', pred,
        originalParent, g.predecessor.1.1, originalOwner, g.owner.1.1, move, g.step.payload,
        height, largest, cf, ownerMeasure, measure, Or.inr ⟨ki, cut, δ, kc, next, bounded⟩⟩
  · have short := regular.isCardinal.1.transitive α shortTree s hs
    exact ((js_phalanx_limit_tail_height_le_l ZC tree maps ωΩ regular short hs as limit dropSteps
      (finiteDrops s hs as limit) (coverage s hs as limit) literal earlier sd tagY).1 ΩY).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
