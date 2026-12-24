import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxPrefixStabilityMeasure

/-! # 原后继的超幂数据与原序列比较数据

记录 Jensen–Steel 4.8 所用的原操作和实际模型代码。共同层证书还保留
同一触发点的内在后继基数，或跨过末根时原首个扩张子的实际长度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 绑定同一后继的施加源、原度数代表、实际商和原坍塌。 -/
structure Js_phalanx_successor_geometry_d
    (ω Ω T Q G E Applied Degrees N L D i s k c b b₀ d p κ ℓ F degree
      P V X U O R Y B ix maps rel q C W e A stage : M.Domain) : Prop where
  step : Js_phalanx_applied_step_d T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree
  owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) c O R
  owner_transitive : M.TransitiveSet O
  predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) b P V
  applied_model : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₀ X U
  locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ ℓ F
  proper : b₀ ≠ b →
    ∃ A a β, M.IsOrdinal a ∧ M.mem β a ∧ Ja_value_d A a P ∧ Ja_value_d A β X
  stage_ordinal : M.IsOrdinal stage
  predecessor_layer : Ja_value_d A stage P
  acceptable : Ra_acceptable_d (ZF.modelsKP Z) A stage
  representatives : Js_degree_representatives_d (ZF.modelsKP Z) ω κ ℓ F X degree B
  quotient : Di_limit_d B ix maps rel q C W
  collapse : Wc_graph_d C W e
  target_bijection : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y
  arrow : b₀ = b → ¬ M.mem s D → ∃ j, It_map_d G k s j ∧ It_active_d Z ω c b₀ d j p
  powers : ∀ n D, M.mem n ω → M.mem D O → Ep_space_d κ n D →
    ∃ H, M.mem H O ∧ Source_d O D H
  classification : ∀ J, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J P V →
    (∀ u, M.mem u P → M.IsOrdinal u → ∃ β X θ μ, M.IsLimitOrdinal β ∧ M.mem β stage ∧
      Ja_value_d A β X ∧ Ra_height_d μ X ∧ Ra_cardinal_cut_d (ZF.modelsKP Z) P θ μ ∧
      M.mem μ Ω ∧ M.mem J X ∧ M.mem u X) ∨
    (∃ γ η, Js_phalanx_largest_cardinal_d Z P γ ∧ M.mem γ Ω ∧ Js_internal_cofinality_d P η γ ∧
      ∀ u, M.mem u γ → ∃ β X θ μ, M.IsLimitOrdinal β ∧ M.mem β stage ∧
        Ja_value_d A β X ∧ Ra_height_d μ X ∧ Ra_cardinal_cut_d (ZF.modelsKP Z) P θ μ ∧
        M.mem μ Ω ∧ M.mem J X ∧ M.mem u X)
  exchange_cardinality : ∀ h v l, M.mem h i → Rd_entry_d h v N → Rd_entry_d h l L →
    M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l O ∧
      ∀ a f, M.mem a l → M.mem f O → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a l

/-- 实际节点对的共同序列层与索引长度。跨越原根段时，长度读自同一个首扩张子。 -/
structure Js_phalanx_comparison_geometry_d (ω a Q E L H : M.Domain) : Prop where
  cut_ordinal : ∀ i cut, Rd_entry_d i cut L → M.IsOrdinal cut
  local_section : ∀ {i j b d X R Y S κ δ cut p}, M.mem i j →
    Rd_entry_d i b Q → Rd_entry_d j d Q → KPair_d M b X R → KPair_d M d Y S →
    Js_internal_cardinal_successor_d Z X κ δ → (δ = cut ∨ M.mem δ cut) →
    (i = a ∨ M.mem a i) → Rd_entry_d i p E → Rd_entry_d i cut L →
    ∃ κ₀ ℓ F ρ, It_payload_d p κ₀ ℓ F ∧ Rd_entry_d i ρ H ∧
      Js_phalanx_measure_comparison_d Z ω κ δ ρ X R Y S
  first_section : ∀ {i j b d X R Y S κ δ cut c W V p}, M.mem i j →
    Rd_entry_d i b Q → Rd_entry_d j d Q → KPair_d M b X R → KPair_d M d Y S →
    Js_internal_cardinal_successor_d Z X κ δ → (δ = cut ∨ M.mem δ cut) →
    M.mem i a → Rd_entry_d a c Q → KPair_d M c W V → Rd_entry_d a p E → Rd_entry_d i cut L →
    M.mem cut W ∧ (∀ ζ f, M.mem ζ cut → M.mem f W → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ cut) ∧
    ∃ κ₀ ℓ F ρ, It_payload_d p κ₀ ℓ F ∧ Rd_entry_d a ρ H ∧
      Js_phalanx_measure_comparison_d Z ω κ cut ρ W V Y S

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
