import Conjectures.YesMetaSetTheory.JensenSteelStackArchiveCriticalSet.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseOrdinalCofinalEnumeration
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

theoremₛ lcrt_stage_edges_of_branch_l
    {H T S B : M.Domain}
    (order : It_order_d H T)
    (branch : It_branch_d H T B)
    (stageOnBranch : M.MemberSubset S B) :
    ∀ x y, M.mem x S → M.mem y S → M.mem x y → Rd_entry_d x y T := by
  intro x y hx hy hxy
  exact It_branch_d.forward_l order branch
    (stageOnBranch x hx) (stageOnBranch y hy) (Or.inr hxy)

variable (Z : M.Models ZF)

theoremₛ lcrt_stage_chain_eventual_edge_of_decoded_predecessor_l
    {ω U H T Q G E W Code C S Idx B : M.Domain} {tag : Fin 5 → M.Domain}
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (order : It_order_d H T)
    (branch : It_branch_d H T B)
    (stages : M.MemberSubset H U)
    (stageEnum : Fn0_d ω H S)
    (stageOnBranch : ∀ n v, Rd_entry_d n v S → M.mem v B)
    (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) S ω U)
    (selectedStage : ∀ a i x, Rd_entry_d a i Idx → Rd_entry_d i x E → M.mem x H)
    (selectedOnBranch : ∀ a i x, Rd_entry_d a i Idx → Rd_entry_d i x E → M.mem x B)
    {a i x y : M.Domain}
    (hai : Rd_entry_d a i Idx)
    (hiy : Rd_entry_d i y E)
    (bit : Lcrt_stage_bit_d ω E Code C tag a i x y) :
    Lcrt_stage_predecessor_d ω Idx E T x ∧
      ∃ cutoff, M.mem cutoff U ∧
        ∀ b z, Rd_entry_d b z S → M.mem cutoff z → Rd_entry_d x z T := by
  have edge : Rd_entry_d x y T := Lcrt_stage_bit_d.tree_l Z real bit
  have aω : M.mem a ω := (real.enumeration.bound_l bit.1).1
  have cone : Lcrt_stage_predecessor_d ω Idx E T x :=
    ⟨a, aω, i, y, hai, hiy, edge⟩
  have yH : M.mem y H := selectedStage a i y hai hiy
  have yU : M.mem y U := stages y yH
  have yB : M.mem y B := selectedOnBranch a i y hai hiy
  obtain_dep ⟨Range, rangeS, unionS⟩ := cofinal.isLimit.2.2
  obtain_dep ⟨cutoff, cutoffRange, hyCutoff⟩ := (unionS y).mp yU
  obtain_dep ⟨b, hb⟩ := (rangeS cutoff).mp cutoffRange
  have cutoffH : M.mem cutoff H := (stageEnum.bound_l hb).2
  have cutoffU : M.mem cutoff U := stages cutoff cutoffH
  have cutoffR : M.mem cutoff Range := (rangeS cutoff).mpr ⟨b, hb⟩
  have cutoffB : M.mem cutoff B := stageOnBranch b cutoff hb
  have hyCutoffT : Rd_entry_d y cutoff T :=
    It_branch_d.forward_l order branch yB cutoffB (Or.inr hyCutoff)
  refine ⟨cone, cutoff, cutoffU, ?_⟩
  intro c z hcz hcutz
  have zR : M.mem z Range := (rangeS z).mpr ⟨c, hcz⟩
  have hcutoffZ : Rd_entry_d cutoff z T :=
    lcrt_stage_edges_of_branch_l order branch
      (fun v hv => by
        obtain_dep ⟨n, hn⟩ := (rangeS v).mp hv
        exact stageOnBranch n v hn)
      cutoff z cutoffR zR hcutz
  exact order.trans x y z edge (order.trans y cutoff z hyCutoffT hcutoffZ)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
