import Conjectures.YesMetaSetTheory.JensenSteelTerminalCoordinateSharedNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitBranchSquare
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessNativeLimitApplication

/-! # Claim 5.4：主动极限应用的后继读回

本叶用较早的相干前缀恢复同一个无掉落极限活动行，再执行已有的原生短超幂
应用。新添的不是另一份恢复证书，而是实际后继上的操作列读回：原极限结点及其严格前驱成为新结点的严格前驱集，原枝入腿的交换方块在同一后继图 `G'` 中继续成立。
树序、模型表、映射表、测度短图与 resultant predecessor 均保持原对象。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

/-- The new node has the old limit node and its original predecessors. -/
theoremₛ js_least_witness_limit_successor_branch_readback_l
    {ω α ξ T Q G d Y S τ Ξ W E β U Q' G' E' : M.Domain}
    (system : Js_least_witness_limit_system_d (ZFC.models_zf_l CM) ω α ξ T Q G d Y S τ Ξ W)
    (extension : It_extension_d α ξ ξ T Q G E β U Q' G' E') :
    ∀ i, Rd_entry_d i α U ↔ i = α ∨ i = ξ ∨ (M.mem i ξ ∧ Rd_entry_d i ξ T) := by
  intro i
  constructor
  · intro edge
    rcases (extension.2.1 i α).mp edge with old | ⟨_, self | below⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) α (system.diagram.order.bound i α old).2).elim
    · exact Or.inl self
    · rcases system.diagram.order.forward i ξ below with same | before
      · exact Or.inr (Or.inl same)
      · exact Or.inr (Or.inr ⟨before, below⟩)
  · rintro (self | same | ⟨_, below⟩)
    · exact (extension.2.1 i α).mpr (Or.inr ⟨rfl, Or.inl self⟩)
    · subst i
      exact (extension.2.1 ξ α).mpr
        (Or.inr ⟨rfl, Or.inr (system.diagram.order.refl ξ system.limit_mem)⟩)
    · exact (extension.2.1 i α).mpr (Or.inr ⟨rfl, Or.inr below⟩)

/-- 相干前缀恢复的原生活动行在实际后继上留下真实操作，并且后继图保留
    原共尾枝的交换方块。这里不另给恢复证书、裸前驱列或交换律。 -/
theoremₛ js_least_witness_limit_active_application_readback_of_coherent_prefixes_no_drop_l
    {ω c₀ a α ξ T Q G E H d OwnerCarrier OwnerRelation
      SourceCarrier SourceRelation κ K K' L F τ Ξ W
      Applied Degree N Length Drop : M.Domain}
    (tree : It_pnice_d (ZFC.models_zf_l CM) ω c₀ α T Q G E H)
    (system : Js_least_witness_limit_system_d (ZFC.models_zf_l CM) ω α ξ T Q G d
      SourceCarrier SourceRelation τ Ξ W)
    (tables : Js_phalanx_tables_d (ZFC.models_zf_l CM) a ξ T Q G E Applied Degree N Length Drop)
    (succ : M.SuccessorOf α ξ)
    (branch : It_branch_d ξ T Ξ)
    (prefixes : ∀ η i m X R incoming,
      M.mem η Ξ →
      Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d SourceCarrier SourceRelation W
        η i m X R incoming →
      ∃ U Q' G' E' A' K' N' L' D',
        Js_least_witness_limit_prefix_coherence_d
          (ZFC.models_zf_l CM) ω a η ξ T Q G E d SourceCarrier SourceRelation W
          Applied Degree N Length Drop U Q' G' E' A' K' N' L' D')
    (stable : ∃ i m A B incoming,
      M.mem τ Ξ ∧
      Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d SourceCarrier SourceRelation W
        τ i m A B incoming ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m SourceCarrier SourceRelation ∧
      Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m SourceCarrier SourceRelation)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d OwnerCarrier OwnerRelation)
    (owner : Ic_model_d (ZFC.models_zf_l CM) ω κ K OwnerCarrier OwnerRelation)
    (source : Ic_model_d (ZFC.models_zf_l CM) ω κ K' SourceCarrier SourceRelation)
    (agree : Ea_agree_d ω κ SourceCarrier OwnerCarrier)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω OwnerCarrier OwnerRelation κ L F)
    (strength : Ex_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ L OwnerCarrier F)
    (inacc : Sc_inaccessible_d ω OwnerCarrier L)
    (above : ∀ i μ, Rd_entry_d i μ H → M.mem μ L)
    (moveFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) E)
    (fresh : ∀ x, ¬ Rd_entry_d ξ x E) :
    ∃ β U Q' G' E' b j p,
      It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ L F d b j ∧
      It_payload_d p κ L F ∧
      It_active_d (ZFC.models_zf_l CM) ω d d b j p ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) E' ∧
      (∀ i x, Rd_entry_d i x E' ↔ Rd_entry_d i x E ∨ i = ξ ∧ x = p) ∧
      It_step_d (ZFC.models_zf_l CM) ω U Q' G' E' ξ α ∧
      It_extension_d α ξ ξ T Q G E β U Q' G' E' ∧
      Rd_entry_d ξ p E' ∧
      It_pred_d U ξ α ∧
      Rd_entry_d α b Q' ∧ It_map_d G' ξ α j ∧
      (∀ i, Rd_entry_d i α U ↔ i = α ∨ i = ξ ∨ (M.mem i ξ ∧ Rd_entry_d i ξ T)) ∧
      (∀ ξ₀ η i m A B incoming j' n C D incoming',
        M.mem ξ₀ Ξ → M.mem η Ξ → M.mem ξ₀ η →
        Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d SourceCarrier SourceRelation W
          ξ₀ i m A B incoming →
        Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d SourceCarrier SourceRelation W
          η j' n C D incoming' →
        ∃ h, It_map_d G' i j' h ∧ It_comp_d h incoming' incoming) := by
  have recovery : Js_least_witness_limit_active_row_recovery_d CM
      ω α ξ T Q G d SourceCarrier SourceRelation τ Ξ W :=
    js_least_witness_limit_active_row_recovery_of_coherent_prefixes_l CM
      system tables succ branch prefixes stable
  obtain ⟨β, U, Q', G', b, j, p, ultra, payload, active,
    extension, pred, targetRow, edge⟩ :=
    js_least_witness_native_limit_active_row_application_no_drop_l CM tree recovery
      mx owner source agree loc strength inacc above
  have sourceRow : Rd_entry_d ξ d Q' :=
    extension.2.2.1 ξ d system.row
  obtain ⟨E', movedFunction, readMoves, step, extended⟩ :=
    js_least_witness_active_successor_l (ZFC.models_zf_l CM) extension moveFunction fresh pred
      sourceRow sourceRow targetRow edge active
  have moved : Rd_entry_d ξ p E' :=
    (readMoves ξ p).mpr (Or.inr ⟨rfl, rfl⟩)
  have branchReadback : ∀ i, Rd_entry_d i α U ↔ i = α ∨ i = ξ ∨ (M.mem i ξ ∧ Rd_entry_d i ξ T) :=
    js_least_witness_limit_successor_branch_readback_l CM system extended
  have branchSquares : ∀ ξ₀ η i m A B incoming j' n C D incoming',
      M.mem ξ₀ Ξ → M.mem η Ξ → M.mem ξ₀ η →
      Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d SourceCarrier SourceRelation W
        ξ₀ i m A B incoming →
      Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d SourceCarrier SourceRelation W
        η j' n C D incoming' →
      ∃ h, It_map_d G' i j' h ∧ It_comp_d h incoming' incoming := by
    intro ξ₀ η i m A B incoming j' n C D incoming' hξ₀ hη hξη leg₀ leg₁
    obtain ⟨h, hh, comp⟩ := recovery.commute ξ₀ η i m A B incoming
      j' n C D incoming' hξ₀ hη hξη leg₀ leg₁
    have hj'α : M.mem j' α := (system.diagram.order.bound i j' (It_diagram_d.map_bound_l (ZFC.models_zf_l CM) system.diagram hh)).2
    exact ⟨h, (extension.2.2.2.1 i j' h hj'α).mpr hh, comp⟩
  exact ⟨β, U, Q', G', E', b, j, p, ultra, payload, active,
    movedFunction, readMoves, step, extended, moved, pred, targetRow, edge,
    branchReadback, branchSquares⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
