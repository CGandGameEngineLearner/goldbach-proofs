import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapseForbiddenRowTransport

import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingHullFullCapture


/-! # 真实种子厚壳的栈档案参数

第 111 轮的禁限临界行输运以 `Rd_entry_d archiveB archive j` 为输入。本稿从
真实种子厚壳的实际坍塌 `Q → B` 生产这条边：目标侧档案只需是 `B` 的元素，
坍塌的满射性给出 `Q` 中的原像，原逆图公式给出同一 `j` 上的实际图边。
不需要声称目标档案本身属于 `Q`，也不需要把 `M.mem archive Q` 送入一个
只定义在 `Q` 上的全函数。

源档案的临界点集合仍由原来的 `js_stack_archive_critical_set_exists_l`
生产，因而保留逐点读回。原有厚壳交、强厚种子、精确高度、无界原像与精确
像公式均不变；本稿只增加档案参数及其消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal Stacking

universe u
variable {M : Structure.{u}}

section ArchiveParameter

variable (V : M.Models ZFC)

/-- 目标侧档案沿真实坍塌的原像。原像由 `Mc_iso_d.onto` 生产；
`Mc_map_d.function` 只用于 `bound_l` 读取该满射见证的定义域。 -/
theoremₛ js_collapsing_archive_parameter_preimage_l
    (Z : M.Models ZF)
    {X Q B F j archiveB : M.Domain}
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) y x j ↔ Rd_entry_d x y F)
    (QX : M.MemberSubset Q X)
    (archiveBMem : M.mem archiveB B) :
    ∃ archive, M.mem archive Q ∧ M.mem archive X ∧
      Rd_entry_d archiveB archive j := by
  obtain ⟨archive, entry⟩ := collapse.onto archiveB archiveBMem
  have archiveQ : M.mem archive Q := (collapse.function.bound_l entry).1
  exact ⟨archive, archiveQ, QX archive archiveQ,
    (reverse archive archiveB).mpr entry⟩

/-- 生产源档案及其精确临界点读回。源档案是目标实际栈档案在同一坍塌下的
原像；临界点谓词仍是原来的 `Js_stack_archive_critical_point_d`。 -/
theoremₛ js_collapsing_archive_parameter_critical_set_l
    (Z : M.Models ZF)
    {X Q B F j archiveB : M.Domain}
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) y x j ↔ Rd_entry_d x y F)
    (QX : M.MemberSubset Q X)
    (archiveBMem : M.mem archiveB B) :
    ∃ archive critical,
      M.mem archive Q ∧ M.mem archive X ∧ Rd_entry_d archiveB archive j ∧
      (∀ μ, M.mem μ critical ↔ Js_stack_archive_critical_point_d archive μ) := by
  obtain ⟨archive, archiveQ, archiveX, archiveEdge⟩ :=
    js_collapsing_archive_parameter_preimage_l Z collapse reverse QX archiveBMem
  obtain ⟨critical, criticalRead⟩ := js_stack_archive_critical_set_exists_l Z archive
  exact ⟨archive, critical, archiveQ, archiveX, archiveEdge, criticalRead⟩

/-- 第 111 轮消费者的档案参数接线。`archiveEdge` 不是输入：它由上面的
满射原像生产。源档案生产出来后，结论继续接受该实际源档案的
`readAllowed`，避免在档案原像存在之前预先固定源档案或临界集。 -/
theoremₛ js_local_core_collapse_archive_parameter_strong_thick_l
    {ω Ω τ c e X R B R' j Q F allowed Γ ΓB archiveB : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F)
    (QX : M.MemberSubset Q X)
    (archiveBMem : M.mem archiveB B)
    (nx : Nonempty {x // M.mem x X})
    (pair : ∀ x y, M.mem x X → M.mem y X → ∃ p, M.mem p X ∧ Pair_d M p x y)
    (nxB : Nonempty {x // M.mem x B})
    (pairB : ∀ x y, M.mem x B → M.mem y B → ∃ p, M.mem p B ∧ Pair_d M p x y)
    (inside : M.MemberSubset Ω X) (height : Ra_height_d Ω X) (heightB : Ra_height_d Ω B)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j)
    (unbounded : Oc_unbounded_d Ω ΓB) :
    ∃ archive critical,
      M.mem archive Q ∧ M.mem archive X ∧ Rd_entry_d archiveB archive j ∧
      (∀ μ, M.mem μ critical ↔ Js_stack_archive_critical_point_d archive μ) ∧
      ∀ (readAllowed : ∀ a, M.mem a allowed ↔
          ∃ ha : M.mem a Ω, ∃ μ : (rt_model_l X nx).Domain,
            (rt_model_l X nx).IsCofinality (rt_pair_l trX nx (ZFC.models_zf_l V).1 pair) μ
              ⟨a, inside a ha⟩ ∧ ¬ M.mem μ.val critical),
        Rd_entry_d τ τ j →
        (∀ i, M.mem i τ → Rd_entry_d i i j) →
        (∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ δ →
          Oc_acc_d ΓB δ → ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s τ δ ∧
            ∀ i x, M.mem i τ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB) →
        ∃ criticalB allowedB,
          (∀ ν, M.mem ν criticalB ↔ Js_stack_archive_critical_point_d archiveB ν) ∧
          (∀ b, M.mem b allowedB ↔
            ∃ hb : M.mem b Ω, ∃ ν : (rt_model_l B nxB).Domain,
              (rt_model_l B nxB).IsCofinality (rt_pair_l trB nxB (ZFC.models_zf_l V).1 pairB) ν
                ⟨b, ((heightB b).mp hb).1⟩ ∧ ¬ M.mem ν.val criticalB) ∧
          Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowedB ΓB := by
  obtain ⟨archive, critical, archiveQ, archiveX, archiveEdge, criticalRead⟩ :=
    js_collapsing_archive_parameter_critical_set_l (ZFC.models_zf_l V) collapse reverse QX archiveBMem
  refine ⟨archive, critical, archiveQ, archiveX, archiveEdge, criticalRead, ?_⟩
  intro readAllowed τj fixedLength internalSequences
  obtain ⟨criticalB, allowedB, criticalReadB, readAllowedB, strongB⟩ :=
    js_local_core_collapse_forbidden_row_strong_thick_l V hω regularΩ trB trX
      target model map archiveEdge nx pair nxB pairB inside height heightB strong image read
      unbounded criticalRead readAllowed τj fixedLength internalSequences
  exact ⟨criticalB, allowedB, criticalReadB, readAllowedB, strongB⟩

/-- 从真实种子厚壳生产器到档案参数的端到端接口。结论逐项保留第 108 轮的
原厚壳真值、强厚种子、原壳、精确高度、无界性、精确像公式，并额外接受
目标侧实际栈档案 `archiveB ∈ B`，生产其源侧原像和临界点读回。 -/
theoremₛ js_local_core_collapse_seed_archive_parameter_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ U Q Γ H B F j e R' ΓB,
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧ M.MemberSubset Γ base ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧
      (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j ∧ Ra_height_d Ω B ∧
      M.MemberSubset ΓB Ω ∧ M.MemberSubset ΓB B ∧
      Oc_unbounded_d Ω ΓB ∧ Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ ∧
      (∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j) ∧
      ∀ archiveB, M.mem archiveB B →
        ∃ archive critical,
          M.mem archive Q ∧ M.mem archive X ∧ Rd_entry_d archiveB archive j ∧
          (∀ μ, M.mem μ critical ↔ Js_stack_archive_critical_point_d archive μ) := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull,
    trace, trB, collapse, reverse, target, map, heightB, ΓB, ΓBΩ, ΓBB, unbounded, image, read⟩ :=
    js_thick_collapsing_seed_pullback_l V hω regularΩ regularτ ωΩ τΩ height top baseThick src
      largest model graph skolem labels rows
  have QX : M.MemberSubset Q X := fun x hx => ((definition x).mp hx).1
  refine ⟨U, Q, Γ, H, B, F, j, e, R', ΓB, spec, definition, strong, Γbase, hull, trace,
    trB, collapse, reverse, target, map, heightB, ΓBΩ, ΓBB, unbounded, image, read, ?_⟩
  intro archiveB archiveBMem
  exact js_collapsing_archive_parameter_critical_set_l (ZFC.models_zf_l V) collapse reverse QX archiveBMem

/-- The original indexed archive belongs to the same collapsing hull when
its index and its selection graph are present there. Uniqueness of the graph
entry reflects the specific archive through the original Skolem hull. -/
theoremₛ js_collapsing_indexed_archive_edge_of_hull_l
    {ω X T K Γ H c R p C S T₀ D₀ K₀
      Q B F j selector domain range index archive : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H) (sameHull : H = Q)
    (selectorH : M.mem selector H) (indexH : M.mem index H)
    (selectorFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) selector domain range)
    (archiveX : M.mem archive X) (selected : Rd_entry_d index archive selector)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) :
    ∃ archiveB, M.mem archive Q ∧ M.mem archiveB B ∧
      Rd_entry_d archiveB archive j := by
  have archiveH :=
    js_thick_hull_relation_mem_l (ZFC.models_zf_l V) hω trX model skolem labels rows hull
      selectorH indexH archiveX selected (selectorFn.1.2 index)
  have archiveQ := sameHull ▸ archiveH
  obtain_dep ⟨archiveB, archiveBB, entry⟩ := collapse.function.2.1 archive archiveQ
  exact ⟨archiveB, archiveQ, archiveBB, (reverse archive archiveB).mpr entry⟩

/-- The actual archive selected in the uncollapsed hull supplies the graph
edge for transferring forbidden critical points. Its activity is checked
against the original stack and its original passive cuts. -/
theoremₛ js_collapsing_indexed_archive_forbidden_critical_forward_l
    {ω X T K Γ H c R p C S T₀ D₀ K₀ e Q B R' F j
      selector domain range index archive τ constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet stackHeight : M.Domain}
    (hω : M.IsOmega ω) (trX : M.TransitiveSet X) (trB : M.TransitiveSet B)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R')
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H) (sameHull : H = Q)
    (selectorH : M.mem selector H) (indexH : M.mem index H)
    (selectorFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) selector domain range)
    (archiveX : M.mem archive X) (selected : Rd_entry_d index archive selector)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F)
    (rowBelow : ∀ row, M.mem row archive → Je_seq_index_below_d row stackHeight)
    (recover : ∀ i, M.mem i stackHeight → ∃ code carrier height passive top,
      M.mem code candidateSet ∧ Rd_quad_d code carrier height passive top ∧ M.mem i height ∧
      ∀ α κ E row, Rd_triple_d row α κ E → (α = i ∨ M.mem α i) →
        (M.mem row archive ↔ M.mem row passive))
    (activeRows : ∀ {code carrier height passive top}, M.mem code candidateSet →
      Rd_quad_d code carrier height passive top → ∀ row α κ E, M.mem row passive →
      Rd_triple_d row α κ E → ∃ stage, Js_stack_active_critical_row_d (ZFC.models_zf_l V) ω constructionLength
        treeOrder modelTable mapTable moveTable ownerTable rowTable stage α row κ E)
    (forbidden : ∀ {stage α row κ E}, Js_stack_active_critical_row_d (ZFC.models_zf_l V) ω constructionLength
      treeOrder modelTable mapTable moveTable ownerTable rowTable stage α row κ E →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ κ) :
    ∃ archiveB criticalB, M.mem archive Q ∧ M.mem archiveB B ∧
      Rd_entry_d archiveB archive j ∧
      (∀ ν, M.mem ν criticalB ↔ Js_stack_archive_critical_point_d archiveB ν) ∧
      ∀ ν μ, Rd_entry_d ν μ j → M.mem ν criticalB →
        Js_stack_archive_critical_point_d archive μ ∧ ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ μ := by
  obtain_dep ⟨archiveB, archiveQ, archiveBB, archiveEdge⟩ :=
    js_collapsing_indexed_archive_edge_of_hull_l V hω trX model skolem labels rows
      hull sameHull selectorH indexH selectorFn archiveX selected collapse reverse
  obtain_dep ⟨criticalB, criticalRead⟩ := js_stack_archive_critical_set_exists_l (ZFC.models_zf_l V) archiveB
  refine ⟨archiveB, criticalB, archiveQ, archiveBB, archiveEdge, criticalRead, ?_⟩
  intro ν μ criticalEdge criticalMember
  exact js_collapsing_forbidden_critical_forward_l V hω trB trX target model map
    archiveEdge criticalEdge ((criticalRead ν).mp criticalMember)
    rowBelow recover activeRows forbidden

end ArchiveParameter

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
