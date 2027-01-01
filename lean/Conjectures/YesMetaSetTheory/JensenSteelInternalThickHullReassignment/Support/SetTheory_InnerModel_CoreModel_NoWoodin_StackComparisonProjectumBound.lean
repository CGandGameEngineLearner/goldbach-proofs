import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.StackingCertifiedPassiveCutpointTrace.TrueCutpointPassivePrefix
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullReassignment.Support.SetTheory_InnerModel_FineStructure_ProjectumSuccessor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensation

/-! # 比较末模型的内部后继约束候选高度

在比较的同一扩张子序列中，候选的原生第一投影遗漏集出现在紧邻的 Jensen
后继层。该层的可接受性给出实际编号，用末模型自身的后继基数限制候选高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在候选的原谓词迹上取实际 Σ₁ 遗漏集。末模型中的紧邻后继读回这个集合，
    同时产生从整个候选到 Ω 的单射。于是候选高度严格低于末模型的 Ω⁺。 -/
theoremₛ js_stack_candidate_first_omission_bound_l
    {ω Ω N n G X η P T c R D F S lam : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Ω F N S)
    (next : Js_internal_cardinal_successor_d Z N Ω lam)
    (on : M.IsOrdinal n) (lastLevel : Ja_value_d G n N)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) G n) (indexed : Je_seq_indexed_d G)
    (xN : M.mem X N) (oη : M.IsOrdinal η)
    (level : Ra_level_d P X) (height : Ra_height_d η X)
    (passive : Je_seq_passive_cut_d G η P) (trace : Ra_cut_d P X T)
    (model : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X T R) (covered : M.MemberSubset Ω X)
    (query : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X Ω D) (missing : ¬ M.mem D X) :
    M.mem η lam ∧ Ra_cut_d G X T ∧ M.mem D N ∧
      ∃ f, M.mem f N ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Ω := by
  obtain_dep ⟨a, oa, pLevel⟩ := level
  have indexedP : Je_seq_indexed_d P := fun p hp => indexed p ((passive p).mp hp).1
  have agrees i κ E p (hi : M.mem i η) (row : Rd_triple_d p i κ E) :
      M.mem p P ↔ M.mem p G :=
    ⟨fun hp => ((passive p).mp hp).1, fun hg => (passive p).mpr ⟨hg, i, hi, κ, E, row⟩⟩
  obtain_dep ⟨_, T', _, _, _, pTrace, gTrace, _, xLevel⟩ :=
    stacking_shared_passive_prefix_l Z (lam := η) oa pLevel height (fun _ hi => hi)
      indexedP indexed agrees
  have traceG : Ra_cut_d G X T := (ra_cut_unique_l Z.1 pTrace trace) ▸ gTrace
  have an := ra_level_lt_l (ZF.models_kpi_l Z) on oa lastLevel xLevel xN
  obtain_dep ⟨b, ob, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) oa
  obtain_dep ⟨Y, yLevel⟩ := ja_value_exists_l (ZF.models_kpi_l Z) G b
  have step := ja_successor_l (ZF.models_kpi_l Z) oa succ xLevel yLevel
  have acceptStep := acceptable a an X Y xLevel step
  obtain_dep ⟨oLam, omegaLam, lamN, cardinal, _⟩ :=
    js_phalanx_internal_successor_numbering_l Z source next
  obtain_dep ⟨dY, f, fY, injective⟩ := Ra_s1_subset_d.acceptable_successor_l Z source.omega oa ob
    xLevel yLevel succ traceG model (oLam.mem omegaLam) covered query missing acceptStep
  have dN := (ja_value_equation_l (ZF.models_kpi_l Z) lastLevel D).mpr ⟨a, an, X, xLevel, Y, step, dY⟩
  have fN := (ja_value_equation_l (ZF.models_kpi_l Z) lastLevel f).mpr ⟨a, an, X, xLevel, Y, step, fY⟩
  have impossible (sub : M.MemberSubset lam η) : False := by
    obtain_dep ⟨g, gN, restricted⟩ := ja_restrict_injection_l Z on lastLevel fN lamN
      source.cardinal_mem injective (fun x hx => ((height x).mp (sub x hx)).1)
    exact js_phalanx_no_small_injection_l Z source oLam lamN cardinal Ω omegaLam g gN restricted
  have bound : M.mem η lam := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oη oLam with eq | lt | gt
    · exact (impossible (fun _ hx => eq.symm ▸ hx)).elim
    · exact lt
    · exact (impossible (oη.transitive lam gt)).elim
  exact ⟨bound, traceG, dN, f, fN, injective⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
