import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxFirstOverflowMeasure
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 严格前缀上的高度反证

Jensen–Steel 4.8 的首个溢出提供原箭头、原临界点和同一正规测度。
前驱与扩张子拥有者重合时，从实际序列行和总性触发定义 4.2(c)。
前驱严格较早时，在原树长为 s 的截取上应用条款 (2)，读取截取仍拥有的交换点。
把回返测度识别为原序列条目的步骤由 `Js_phalanx_returned_measure_absorption_d` 提供。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}}
variable (Z : M.Models ZF)

/-- 序列表按原模型索引保存序列。总性见证须使用该序列中实际的 Jensen 索引行。 -/
def Js_phalanx_sequence_total_d (ω X A κ : M.Domain) : Prop :=
  ∃ ν row ℓ F, M.mem row A ∧ Rd_triple_d row ν κ F ∧ Em_source_d ω κ ℓ X F

/-- 在背景高度的原行上记录定义 4.2(c) 的禁止项。
    高度较短的原行和没有最大基数的原行不会触发此禁止项。 -/
def Js_phalanx_sequence_stable_at_d (ω Ω Q Seq i : M.Domain) : Prop :=
  ∀ {c X R A γ κ}, Rd_entry_d i c Q → KPair_d M c X R → Rd_entry_d i A Seq →
    Ra_height_d Ω X → Js_phalanx_largest_cardinal_d Z X γ → Js_internal_cofinality_d X κ γ →
    ¬ Js_phalanx_sequence_total_d ω X A κ

/-- 在需要条款 (2) 的早节点，把返回的同一 U 交给正规测度入序列引理。
    其输出保留原序列行和产生 U 的原测量式。 -/
def Js_phalanx_returned_measure_absorption_d
    (ω Ω s Q L Seq : M.Domain) : Prop :=
  ∀ {k c X R γ κ δ cut U}, M.mem k s → Rd_entry_d k c Q → KPair_d M c X R →
    Ra_height_d Ω X → Js_phalanx_largest_cardinal_d Z X γ → Js_internal_cofinality_d X κ γ →
    Js_internal_cardinal_successor_d Z X κ δ → Rd_entry_d k cut L →
    (δ = cut ∨ M.mem δ cut) → Js_phalanx_normal_measure_d X κ U →
    ∃ A ν row ℓ F H, Rd_entry_d k A Seq ∧
      M.mem row A ∧ Rd_triple_d row ν κ F ∧ Em_source_d ω κ ℓ X F ∧
      Js_owner_measure_d Z ω X κ ℓ F H U

/-- 当前原操作与其拥有者的实际序列之间的登记。
    序列行的 Jensen 索引与操作载荷的有限支撑长度分别保留。 -/
def Js_phalanx_sequence_moves_d (Q E Seq : M.Domain) : Prop :=
  ∀ {i c X R p κ ℓ F}, Rd_entry_d i c Q → KPair_d M c X R →
    Rd_entry_d i p E → It_payload_d p κ ℓ F →
    ∃ A ν row, Rd_entry_d i A Seq ∧ M.mem row A ∧ Rd_triple_d row ν κ F

/-- 沿原表的输入首次溢出证书闭合两个后继分支。对角分支只使用
    原操作的实际所属、幂集与序列条目。严格较早分支从真正的前缀表
    取回同一 U，再在触发节点的原序列读出导致冲突的总扩张子。 -/
theoremₛ js_phalanx_prior_measure_conflict_l
    {ω Ω a α T Q G E Applied Degrees N L D H Seq s i d Y : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (hs : M.mem s α) (as : M.mem a s) (succ : M.SuccessorOf s i)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d Z ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) v)
    (comparison : Js_phalanx_comparison_geometry_d Z ω a Q E L H)
    (geometry : ∀ {k c b p}, It_pred_d T k s →
      Rd_entry_d i c Q → Rd_entry_d k b Q → Rd_entry_d i p E →
      ∃ b₀ κ ℓ F degree P V X W O R B ix maps rel q C V' e A stage,
        Js_phalanx_successor_geometry_d Z ω Ω T Q G E Applied Degrees N L D i s k c b b₀ d p κ ℓ F
          degree P V X W O R Y B ix maps rel q C V' e A stage)
    (rootsMeasure : ∀ {h j b d X R W V γ κ δ cut U}, M.mem h j → (j = a ∨ M.mem j a) →
      Rd_entry_d h b Q → Rd_entry_d j d Q → KPair_d M b X R → KPair_d M d W V →
      Ra_height_d Ω X → Js_phalanx_largest_cardinal_d Z X γ →
      Js_internal_cofinality_d X κ γ → Js_internal_cardinal_successor_d Z X κ δ →
      Rd_entry_d h cut L → (δ = cut ∨ M.mem δ cut) → ¬ Js_phalanx_normal_measure_d W κ U)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (stable : ∀ h, M.mem h s → Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq h)
    (absorption : Js_phalanx_returned_measure_absorption_d Z ω Ω s Q L Seq)
    (prior : Js_phalanx_prior_measure_d Z ω Ω T Q E L s i) : False := by
  obtain_dep ⟨k, b, P, V, c, O, R, γ, p, κ, ℓ, F, H₀, U, pred, kb, tagP, ic, tagO, ip, payload,
    height, largest, cf, ownerMeasure, _, position⟩ := prior
  rcases position with eq | ⟨ki, cut, δ, kcut, next, bound⟩
  · subst k
    have same := tree.models.2 i b c kb ic
    obtain ⟨sameCarrier, sameRelation⟩ := kpair_injective_l M (same ▸ tagP) tagO
    subst P V
    obtain_dep ⟨_, κ', ℓ', F', _, _, _, _, _, O', R', _, _, _, _, _, _, _, _, _, _, g⟩ :=
      geometry pred ic kb ip
    obtain ⟨sameCritical, sameSupport, sameExtender⟩ := g.step.payload.unique_l payload
    subst κ' ℓ' F'
    obtain ⟨sameOwner, sameMem⟩ := kpair_injective_l M g.owner.1.1 tagO
    subst O' R'
    obtain_dep ⟨O₀, R₀, _, literalOwner, ownerSource⟩ :=
      (sources i c ic).mem_l Z ⟨O, R, g.owner, g.owner_transitive⟩
    obtain ⟨sameSource, sameCode⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) literalOwner.1 g.owner.1
    subst O₀ R₀
    have total := g.locality.measures_l Z ownerSource.omega (ownerSource.read_source_l Z)
      ownerSource.code ownerSource.theory g.powers
    obtain_dep ⟨A, ν, row, seqRow, hrow, tag⟩ := sequenceMoves ic tagO ip payload
    exact stable i succ.predecessor_mem ic tagO seqRow height largest cf ⟨ν, row, ℓ, F, hrow, tag, total⟩
  · obtain_dep ⟨T', Q', G', E', A', K', N', L', D', k', c', b', d', p',
      prefixTree, restriction, pred', ic', kb', _, _, _, _, exchange⟩ :=
      tree.successor_prefix_l Z hs as succ
    have samePred := It_pred_d.unique_l Z tree.order pred' pred hs
    subst k'
    have sameParent := tree.models.2 k b' b ((restriction.model k b').mp kb').2 kb
    subst b'
    have sameOwner := tree.models.2 i c' c ((restriction.model i c').mp ic').2 ic
    subst c'
    obtain_dep ⟨r, hr, nextIndex⟩ := (tree.lambda_domain k).mp ⟨cut, kcut⟩
    obtain_dep ⟨ν, νRow⟩ := (tree.nu_domain k).mpr ⟨r, hr, nextIndex⟩
    have prefixCut := (exchange ki ν cut νRow kcut).2
    have excludesReturned : ¬ Js_phalanx_normal_measure_d P κ U := by
      intro measure
      obtain_dep ⟨A, η, row, len, ext, _, seqRow, hrow, tag, total, _⟩ :=
        absorption pred.1 kb tagP height largest cf next kcut bound measure
      exact stable k pred.1 kb tagP seqRow height largest cf ⟨η, row, len, ext, hrow, tag, total⟩
    exact js_phalanx_prefix_stability_measure_l (ω := ω) (H := H) Z prefixTree
      kb' ic' tagP tagO prefixCut (Or.inr ki) height largest cf next bound
      (comparison.cut_ordinal k cut kcut) (fun _ _ _ => excludesReturned)
      (fun j e W V kj root jRow jCode hp lp cp nc bd =>
        rootsMeasure kj root kb ((restriction.model j e).mp jRow).2 tagP jCode hp lp cp nc kcut bd)
      (fun e erow => by
        obtain_dep ⟨W, V, tag, _⟩ := literal a e ((restriction.model a e).mp erow).2
        exact ⟨W, V, tag.1.1⟩)
      (fun p₀ ik op ex =>
        comparison.local_section ki kb ic tagP tagO next bound ik ((restriction.move k p₀).mp op).2
          ((restriction.lambda k cut).mp ex).2)
      (fun e W V p₀ ka erow code op ex =>
        comparison.first_section ki kb ic tagP tagO next bound ka ((restriction.model a e).mp erow).2
          code ((restriction.move a p₀).mp op).2 ((restriction.lambda k cut).mp ex).2)
      ownerMeasure.2.2.2

variable (ZC : M.Models ZFC)

/-- 从首个高度溢出应用严格前缀的反证。序列稳定性只在已通过高度界的
    先行部分调用。原树的有限下降及实际极限表示由第一次溢出的证明使用。 -/
theoremₛ js_phalanx_height_bound_from_sequence_stability_l
    {ω Ω a α T Q G E Applied Degrees N L D H Seq : M.Domain}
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
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (stabilityOnBoundedPrefix : ∀ {s}, M.mem s α → M.mem a s →
      (∀ h c X R, M.mem h s → Rd_entry_d h c Q → KPair_d M c X R → ¬ M.mem Ω X) →
      ∀ h, M.mem h s → Js_phalanx_sequence_stable_at_d (ZFC.models_zf_l ZC) ω Ω Q Seq h)
    (absorption : ∀ {s}, M.mem s α → M.mem a s →
      Js_phalanx_returned_measure_absorption_d (ZFC.models_zf_l ZC) ω Ω s Q L Seq) :
    ∀ i c X R, Rd_entry_d i c Q → KPair_d M c X R → ¬ M.mem Ω X := by
  intro i c X R row tag overflow
  obtain_dep ⟨s, j, d, Y, S, hs, as, succ, sd, tagY, _, earlier, prior⟩ :=
    js_phalanx_first_overflow_has_prior_measure_l ZC tree maps ωΩ regular shortTree sources literal
      rootsHeight rootsMeasure comparison first successorGeometry dropSteps finiteDrops coverage
      ⟨i, c, X, R, row, tag, overflow⟩
  obtain_dep ⟨Y₀, S₀, target, _⟩ := literal s d sd
  obtain ⟨sameCarrier, sameRelation⟩ := kpair_injective_l M target.1.1 tagY
  subst Y₀ S₀
  exact js_phalanx_prior_measure_conflict_l (d := d) (Y := Y) (ZFC.models_zf_l ZC) tree hs as succ sources literal comparison
    (fun pred owner parent move => successorGeometry hs as succ pred owner parent sd move target)
    rootsMeasure sequenceMoves (stabilityOnBoundedPrefix hs as earlier) (absorption hs as) prior

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
