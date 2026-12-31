import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOverflowStability
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRootStability.LocalCoreRootStability

/-! # Lemma 6.1 的原根截口与首次溢出

原 W 行的交换点至多为其最大基数的背景共尾数。把这个界用于
首次溢出反证的测度吸收义务，吸收证明只需处理其余前驱。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 测度吸收只需在指定 W 根之外给出。原树的模型行和交换点行
    唯一识别出 W 与原根截口，内部后继基数的触发前件随之矛盾。 -/
theoremₛ js_local_core_returned_measure_absorption_l
    {ω Ω a α r s T Q G E Applied Degrees N L D Seq w W S K μ τ exchange : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (wRow : Rd_entry_d r w Q) (wCode : KPair_d M w W S)
    (wCut : Rd_entry_d r exchange L) (cutLe : exchange = τ ∨ M.mem exchange τ)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K W S)
    (wLargest : Js_phalanx_largest_cardinal_d Z W μ) (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ μ)
    (nonRoot : ∀ {k c X R γ κ δ cut U}, k ≠ r → M.mem k s → Rd_entry_d k c Q →
      KPair_d M c X R → Ra_height_d Ω X → Js_phalanx_largest_cardinal_d Z X γ →
      Js_internal_cofinality_d X κ γ → Js_internal_cardinal_successor_d Z X κ δ →
      Rd_entry_d k cut L → (δ = cut ∨ M.mem δ cut) → Js_phalanx_normal_measure_d X κ U →
      ∃ A ν row ℓ F H, Rd_entry_d k A Seq ∧ M.mem row A ∧ Rd_triple_d row ν κ F ∧
        Em_source_d ω κ ℓ X F ∧ Js_owner_measure_d Z ω X κ ℓ F H U) :
    Js_phalanx_returned_measure_absorption_d Z ω Ω s Q L Seq := by
  intro k c X R γ κ δ cut U hk row code height largest cf next cutRow bound measure
  by_cases kr : k = r
  · subst k
    have rowEq := tree.models.2 r c w row wRow
    have modelEq := (kpair_injective_l M (rowEq ▸ code) wCode).1
    subst X
    have cardinalEq := wLargest.unique_l Z source largest
    have cutEq := tree.lambdas.2 r cut exchange cutRow wCut
    exact (js_local_core_exchange_below_cf_successor_l Z
      (cardinalEq.symm ▸ cf) ambient next cutLe (cutEq ▸ bound)).elim
  · exact nonRoot kr hk row code height largest cf next cutRow bound measure

variable (ZC : M.Models ZFC)

/-- 4.8 高度界的根吸收修订版。首个溢出证书仍按原定理产生；当它的前驱是
    指定原根 `r` 时，原根截口排除吸收的触发前件，非根前驱则
    保留原 returned-measure absorption 前提。 -/
theoremₛ js_phalanx_height_bound_from_root_sequence_stability_l
    {ω Ω a r α T Q G E Applied Degrees N L D H Seq w W S K μ τ exchange : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a α T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l ZC) ω a T Q G D)
    (ωΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Ω) (shortTree : M.mem α Ω)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d (ZFC.models_zf_l ZC) ω v)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c)
    (rootsHeight : ∀ i c X R, (M.mem i a ∨ i = a) → Rd_entry_d i c Q →
      KPair_d M c X R → ¬ M.mem Ω X)
    (wRow : Rd_entry_d r w Q) (wCode : KPair_d M w W S)
    (wCut : Rd_entry_d r exchange L) (cutLe : exchange = τ ∨ M.mem exchange τ)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω ω K W S)
    (wLargest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l ZC) W μ) (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) τ μ)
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
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (stabilityOnBoundedPrefix : ∀ {s}, M.mem s α → M.mem a s →
      (∀ h c X R, M.mem h s → Rd_entry_d h c Q → KPair_d M c X R → ¬ M.mem Ω X) →
      ∀ h, M.mem h s → Js_phalanx_sequence_stable_at_d (ZFC.models_zf_l ZC) ω Ω Q Seq h)
    (absorption : ∀ {s k c X R γ κ δ cut U}, M.mem s α → M.mem a s → k ≠ r →
      M.mem k s → Rd_entry_d k c Q → KPair_d M c X R → Ra_height_d Ω X →
      Js_phalanx_largest_cardinal_d (ZFC.models_zf_l ZC) X γ → Js_internal_cofinality_d X κ γ →
      Js_internal_cardinal_successor_d (ZFC.models_zf_l ZC) X κ δ → Rd_entry_d k cut L →
      (δ = cut ∨ M.mem δ cut) → Js_phalanx_normal_measure_d X κ U →
      ∃ A ν row ℓ F H, Rd_entry_d k A Seq ∧ M.mem row A ∧ Rd_triple_d row ν κ F ∧
        Em_source_d ω κ ℓ X F ∧ Js_owner_measure_d (ZFC.models_zf_l ZC) ω X κ ℓ F H U) :
    ∀ i c X R, Rd_entry_d i c Q → KPair_d M c X R → ¬ M.mem Ω X := by
  refine js_phalanx_height_bound_from_sequence_stability_l ZC
    (tree := tree) (maps := maps) (ωΩ := ωΩ) (regular := regular)
    (shortTree := shortTree) (sources := sources) (literal := literal)
    (rootsHeight := rootsHeight) (rootsMeasure := rootsMeasure)
    (comparison := comparison) (first := first)
    (successorGeometry := successorGeometry) (dropSteps := dropSteps)
    (finiteDrops := finiteDrops) (coverage := coverage)
    (sequenceMoves := sequenceMoves)
    (stabilityOnBoundedPrefix := stabilityOnBoundedPrefix)
    (absorption := ?_)
  intro s hs has
  exact js_local_core_returned_measure_absorption_l (ZFC.models_zf_l ZC) tree wRow wCode wCut
    cutLe source wLargest ambient (fun kr hk => absorption hs has kr hk)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
