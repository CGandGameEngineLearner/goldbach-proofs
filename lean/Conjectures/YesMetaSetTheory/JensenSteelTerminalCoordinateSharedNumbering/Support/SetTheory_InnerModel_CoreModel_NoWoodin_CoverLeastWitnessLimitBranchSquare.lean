import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitActiveRowRecovery
import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_SpecialPhalanxCopyOrder

/-! # Claim 5.4：极限枝上实际入腿的交换方块

本叶把极限系统中的具体前驱枝改写成发布的无掉落恢复定理所需的交换律。
枝序来自实际树序，前驱列来自较早的相干前缀，映射与复合来自极限图。
不读取极限阈值处的一致，不假定相同的交换字段，也不处理掉落枝。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

/-- 一个较早高度上的实际 phalanx 前缀，以及它与原 phalanx 的相干数据。

`steps` 与 `limits` 正是 `js_cover_copy_order_l` 所需的共同后继前驱和共同
极限前驱；`top_sync` 记录进入顶列 `η` 的边一致，`predecessor` 读取该前缀中
具体极限腿的前驱列。字段名 `prefix_tree` 避免使用保留标识符
`initialSegment`。 -/
structure Js_least_witness_limit_prefix_coherence_d
    (Z : M.Models ZF) (ω a η ξ T Q G E d Y S W A K N L D
      U Q' G' E' A' K' N' L' D' : M.Domain) : Prop where
  prefix_tree : Js_phalanx_tables_d Z a η U Q' G' E' A' K' N' L' D'
  steps : ∀ i j, M.mem j η → M.mem a j → M.SuccessorOf j i →
    Js_cover_copy_successor_d U T D' D j
  limits : ∀ δ, M.mem δ η → M.mem a δ → M.IsLimitOrdinal δ → ∀ i, M.mem i δ →
    ∃ k, M.mem k δ ∧ Rd_entry_d k δ U ∧ Rd_entry_d k δ T ∧ (i = k ∨ M.mem i k)
  top_sync : ∀ i k, M.mem k η → (Rd_entry_d i η U ↔ Rd_entry_d i η T)
  predecessor : ∀ i m X R incoming,
    Js_least_witness_limit_leg_d Z ω ξ T Q G d Y S W η i m X R incoming →
    It_pred_d U i η

/-- 树序同步把前缀中的具体前驱列搬回原树。 -/
theoremₛ js_least_witness_limit_predecessor_of_order_sync_l
    {η T U j : M.Domain}
    (order : It_order_d η U)
    (sync : ∀ i k, M.mem k η → (Rd_entry_d i k U ↔ Rd_entry_d i k T))
    (topSync : ∀ i k, M.mem k η → (Rd_entry_d i η U ↔ Rd_entry_d i η T))
    (pred : It_pred_d U j η) :
    It_pred_d T j η := by
  refine ⟨pred.1, ?_⟩
  intro i
  have hjηU : Rd_entry_d j η U :=
    (pred.2 j).mpr (Or.inr (order.refl j pred.1))
  have hjη : Rd_entry_d j η T := (topSync j j pred.1).mp hjηU
  constructor
  · intro hi
    rcases (pred.2 i).mp ((topSync i j pred.1).mpr hi) with eq | hij
    · exact Or.inl eq
    · exact Or.inr ((sync i j pred.1).mp hij)
  · rintro (eq | hij)
    · subst i
      exact (topSync η j pred.1).mp ((pred.2 η).mpr (Or.inl rfl))
    · exact (topSync i j pred.1).mp
        ((pred.2 i).mpr (Or.inr ((sync i j pred.1).mpr hij)))

/-- 较早相干前缀的实际共同几何产生原树中的前驱列。 -/
theoremₛ js_least_witness_limit_predecessor_of_coherent_prefix_l
    (Z : M.Models ZF)
    {ω a η ξ T Q G E d Y S W A K N L D U Q' G' E' A' K' N' L' D' : M.Domain}
    (coherent : Js_least_witness_limit_prefix_coherence_d
      Z ω a η ξ T Q G E d Y S W A K N L D U Q' G' E' A' K' N' L' D')
    (tree : Js_phalanx_tables_d Z a ξ T Q G E A K N L D)
    (inside : M.MemberSubset η ξ)
    {i m X R incoming}
    (leg : Js_least_witness_limit_leg_d Z ω ξ T Q G d Y S W η i m X R incoming) :
    It_pred_d T i η := by
  have prefixTree := Js_least_witness_limit_prefix_coherence_d.prefix_tree coherent
  have sync := js_cover_copy_order_l Z prefixTree tree inside
    (Js_least_witness_limit_prefix_coherence_d.steps coherent)
    (Js_least_witness_limit_prefix_coherence_d.limits coherent)
  exact js_least_witness_limit_predecessor_of_order_sync_l prefixTree.order sync
    (Js_least_witness_limit_prefix_coherence_d.top_sync coherent)
    (Js_least_witness_limit_prefix_coherence_d.predecessor coherent
      i m X R incoming leg)

/-- 实际共尾枝和每个极限腿的具体前驱列给出发布恢复定理所需的交换律。 -/
theoremₛ js_least_witness_limit_branch_commute_of_predecessors_l
    (Z : M.Models ZF)
    {ω α ξ T Q G d Y S τ Ξ W : M.Domain}
    (system : Js_least_witness_limit_system_d Z ω α ξ T Q G d Y S τ Ξ W)
    (branch : It_branch_d ξ T Ξ)
    (predecessors : ∀ η i m X R incoming,
      M.mem η Ξ →
      Js_least_witness_limit_leg_d Z ω ξ T Q G d Y S W η i m X R incoming →
      It_pred_d T i η) :
    ∀ ξ₀ η i m A B incoming j n C D incoming',
      M.mem ξ₀ Ξ → M.mem η Ξ → M.mem ξ₀ η →
      Js_least_witness_limit_leg_d Z ω ξ T Q G d Y S W ξ₀ i m A B incoming →
      Js_least_witness_limit_leg_d Z ω ξ T Q G d Y S W η j n C D incoming' →
      ∃ h, It_map_d G i j h ∧ It_comp_d h incoming' incoming := by
  intro ξ₀ η i m A B incoming j n C D incoming' hξ₀ hη hξη leg₀ leg₁
  have hηξ : M.mem η ξ := branch.subset η hη
  have ordα : M.IsOrdinal α := system.diagram.order.ordinal
  have ordξ : M.IsOrdinal ξ := ordα.mem system.limit_mem
  have hηα : M.mem η α :=
    ordα.transitive ξ system.limit_mem η hηξ
  have hηOrd : M.IsOrdinal η := ordα.mem hηα
  have hξηEdge : Rd_entry_d ξ₀ η T := by
    rcases branch.chain ξ₀ η hξ₀ hη with forward | reverse
    · exact forward
    · rcases system.diagram.order.forward η ξ₀ reverse with eq | hηξ₀
      · subst η
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) ξ₀ hξη).elim
      · have hηη : M.mem η η :=
          hηOrd.transitive ξ₀ hξη η hηξ₀
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) η hηη).elim
  have pred₀ : It_pred_d T i ξ₀ := predecessors ξ₀ i m A B incoming hξ₀ leg₀
  have hiξ : M.mem i ξ :=
    ordξ.transitive ξ₀ (branch.subset ξ₀ hξ₀) i pred₀.1
  have hiα : M.mem i α :=
    ordα.transitive ξ system.limit_mem i hiξ
  have hiξ₀ : Rd_entry_d i ξ₀ T :=
    (pred₀.2 i).mpr (Or.inr (system.diagram.order.refl i hiα))
  have hiη : Rd_entry_d i η T := system.diagram.order.trans i ξ₀ η hiξ₀ hξηEdge
  have hiηMem : M.mem i η := hηOrd.transitive ξ₀ hξη i pred₀.1
  have pred : It_pred_d T j η := predecessors η j n C D incoming' hη leg₁
  have hij : Rd_entry_d i j T := by
    rcases (pred.2 i).mp hiη with eq | hij
    · subst i
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) η hiηMem).elim
    · exact hij
  obtain ⟨h, hh⟩ := system.diagram.map_l Z hij
  have incomingMap := system.diagram.elementary i ξ incoming m A B d Y S
    leg₀.incoming_edge leg₀.row system.row leg₀.lower system.target
  have incoming'Map := system.diagram.elementary j ξ incoming' n C D d Y S
    leg₁.incoming_edge leg₁.row system.row leg₁.lower system.target
  have hMap := system.diagram.elementary i j h m A B n C D
    hh leg₀.row leg₁.row leg₀.lower leg₁.lower
  refine ⟨h, hh, ?_⟩
  refine ⟨incomingMap.1.1.1.1, ?_⟩
  intro x z
  constructor
  · intro hxz
    have hxA : M.mem x A := incomingMap.1.1.input_mem_of_pairMember hxz
    obtain ⟨y, hy, hxy⟩ := hMap.1.1.2.2 x hxA
    obtain ⟨y', hy', hyy'⟩ := incoming'Map.1.1.2.2 y
      (hMap.1.1.output_mem_of_pairMember hxy)
    have hxy' : Rd_entry_d x y' incoming :=
      system.diagram.comp i j ξ h incoming' incoming hh leg₁.incoming_edge leg₀.incoming_edge
        x y y' hxy hyy'
    have eq : y' = z := incomingMap.1.1.1.2 x y' z hxy' hxz
    subst y'
    exact ⟨y, hxy, hyy'⟩
  · rintro ⟨y, hxy, hyz⟩
    exact system.diagram.comp i j ξ h incoming' incoming hh leg₁.incoming_edge leg₀.incoming_edge
      x y z hxy hyz

/-- 用较早相干前缀替代裸前驱列输入，直接生产同一个交换律。 -/
theoremₛ js_least_witness_limit_branch_commute_of_coherent_prefixes_l
    (Z : M.Models ZF)
    {ω a α ξ T Q G E d Y S τ Ξ W A K N L D : M.Domain}
    (system : Js_least_witness_limit_system_d Z ω α ξ T Q G d Y S τ Ξ W)
    (tree : Js_phalanx_tables_d Z a ξ T Q G E A K N L D)
    (branch : It_branch_d ξ T Ξ)
    (prefixes : ∀ η i m X R incoming,
      M.mem η Ξ →
      Js_least_witness_limit_leg_d Z ω ξ T Q G d Y S W η i m X R incoming →
      ∃ U Q' G' E' A' K' N' L' D',
        Js_least_witness_limit_prefix_coherence_d
          Z ω a η ξ T Q G E d Y S W A K N L D U Q' G' E' A' K' N' L' D') :
    ∀ ξ₀ η i m A B incoming j n C D incoming',
      M.mem ξ₀ Ξ → M.mem η Ξ → M.mem ξ₀ η →
      Js_least_witness_limit_leg_d Z ω ξ T Q G d Y S W ξ₀ i m A B incoming →
      Js_least_witness_limit_leg_d Z ω ξ T Q G d Y S W η j n C D incoming' →
      ∃ h, It_map_d G i j h ∧ It_comp_d h incoming' incoming := by
  apply js_least_witness_limit_branch_commute_of_predecessors_l Z system branch
  intro η i m X R incoming hη leg
  obtain ⟨U, Q', G', E', A', K', N', L', D', coherent⟩ :=
    prefixes η i m X R incoming hη leg
  have hηξ : M.mem η ξ := branch.subset η hη
  have inside : M.MemberSubset η ξ := fun x hx =>
    tree.order.ordinal.transitive η hηξ x hx
  exact js_least_witness_limit_predecessor_of_coherent_prefix_l Z coherent tree inside leg

section

variable (CM : M.Models ZFC)

/-- 实际消费者：由相干前缀生产交换律，再构造发布的无掉落极限行恢复证书。 -/
theoremₛ js_least_witness_limit_active_row_recovery_of_coherent_prefixes_l
    {ω a α ξ T Q G E d Y S τ Ξ W Applied Degree N L D : M.Domain}
    (system : Js_least_witness_limit_system_d (ZFC.models_zf_l CM) ω α ξ T Q G d Y S τ Ξ W)
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l CM) a ξ T Q G E Applied Degree N L D)
    (succ : M.SuccessorOf α ξ)
    (branch : It_branch_d ξ T Ξ)
    (prefixes : ∀ η i m X R incoming,
      M.mem η Ξ →
      Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d Y S W η i m X R incoming →
      ∃ U Q' G' E' A' K' N' L' D',
        Js_least_witness_limit_prefix_coherence_d
          (ZFC.models_zf_l CM) ω a η ξ T Q G E d Y S W Applied Degree N L D U Q' G' E' A' K' N' L' D')
    (stable : ∃ i m A B incoming,
      M.mem τ Ξ ∧
      Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d Y S W τ i m A B incoming ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m Y S ∧ Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m Y S) :
    Js_least_witness_limit_active_row_recovery_d CM ω α ξ T Q G d Y S τ Ξ W := by
  apply js_least_witness_limit_active_row_recovery_no_drop_l CM system succ
  · exact js_least_witness_limit_branch_commute_of_coherent_prefixes_l (ZFC.models_zf_l CM)
      system tree branch prefixes
  · exact stable

end

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
