import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.Model.SetTheory.Source.Relation

/-! # 由实际小呈示证明遗传小对象的覆盖

《Measures in Mice》推论 2.10 所需覆盖的局部构造。先将原单射改读为其值域上的
双射，再把原传递集合的隶属关系拉回这个值域。目标内坍塌恢复同一个传递集合
与同一逆编号，值域可以是 κ 的真子集。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 任意实际源内单射 `f : B ↪ κ` 给出 `B` 的目标内坍塌，并恢复原单射图。 -/
theoremₛ js_phalanx_small_transitive_cover_l
    {ω κ K X R K' Y S B f : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (subsets : Ea_subset_d ω κ X Y) (ord : M.IsOrdinal κ)
    (trans : M.TransitiveSet B) (hBX : M.mem B X) (hfX : M.mem f X)
    (index : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f B κ) : M.mem B Y ∧ M.mem f Y := by
  obtain_dep ⟨c, mx⟩ := source.code
  obtain_dep ⟨d, my⟩ := target.code
  obtain_dep ⟨A, hAX, range⟩ := sc_range_source_l Z source.omega source.transitive mx source.theory hfX
  have fn := fn0_of_function_l (ZF.modelsKP Z) index.1
  have sub : M.MemberSubset A κ := by
    intro a ha
    obtain_dep ⟨b, hba⟩ := (range a).mp ha
    exact (fn.bound_l hba).2
  have narrow := fn.retarget_l (fun b a hba => (range a).mpr ⟨b, hba⟩)
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f B A :=
    ⟨⟨fn0_function_l (ZF.modelsKP Z) narrow, index.2⟩, fun a ha => by
      obtain_dep ⟨b, hba⟩ := (range a).mp ha
      exact ⟨b, (fn.bound_l hba).1, hba⟩⟩
  obtainₛ e, be, reverse := ⟪invₛ(f)⟫ via bij
  have heX := sc_inverse_mem_l Z source.omega source.transitive mx source.theory hBX hAX hfX
    (fn0_of_function_l (ZF.modelsKP Z) be.1.1) reverse
  obtain_dep ⟨T, hTX, bounded, iso⟩ := ep_transitive_code_l Z source trans heX be
  have hAY := subsets.set_l Z source target hAX sub
  obtain_dep ⟨g, hgY, identity, diag⟩ := sc_identity_l Z target.omega target.transitive my target.theory hAY
  have incl : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g A κ :=
    ⟨fn0_function_l (ZF.modelsKP Z) (identity.mono_target_l sub), fun a b z haz hbz =>
      ((diag a z).mp haz).2.trans ((diag b z).mp hbz).2.symm⟩
  have small : Sc_small_d Y A := ⟨κ, g, target.cardinal_mem, hgY, Sc_index_d.of_injection_l (ZF.modelsKP Z) ord incl⟩
  obtain ⟨hBY, heY⟩ := subsets.collapse_l Z source target hAY small hTX
    (fun p hp => by
      obtain_dep ⟨a, ha, b, hb, hpair⟩ := bounded p hp
      exact ⟨a, sub a ha, b, sub b hb, hpair⟩) iso
  exact ⟨hBY, sc_inverse_mem_l Z target.omega target.transitive my target.theory hAY hBY heY narrow
    (fun b a => (reverse a b).symm)⟩

/-- 对每个遗传小对象，复合原传递容器的小编号与较低序数的原编号。
    在目标中实际重建该容器后，由传递性回收原对象。 -/
theoremₛ js_phalanx_hereditary_cover_l
    {ω κ K X R K' Y S ν H : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (subsets : Ea_subset_d ω κ X Y) (ord : M.IsOrdinal κ) (hν : M.mem ν X)
    (smallOrdinal : ∀ μ, M.mem μ ν → ∃ q, M.mem q X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q μ κ)
    (present : ∀ x, M.mem x H → ∃ T μ f, M.TransitiveSet T ∧ M.mem x T ∧ M.mem T X ∧
      M.mem μ ν ∧ M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f T μ) : M.MemberSubset H Y := by
  obtain_dep ⟨c, model⟩ := source.code
  intro x hx
  obtain_dep ⟨T, μ, f, trans, hxT, hTX, hμν, hfX, fInj⟩ := present x hx
  obtain_dep ⟨q, hqX, qInj⟩ := smallOrdinal μ hμν
  have hμX := source.transitive ν hν μ hμν
  have ff := fn0_of_function_l (ZF.modelsKP Z) fInj.1
  have fq := fn0_of_function_l (ZF.modelsKP Z) qInj.1
  obtain_dep ⟨g, hg, broad⟩ := sc_compose_l Z source.omega source.transitive model source.theory
    hTX hμX hfX hqX ff (fq.mono_target_l (source.transitive κ source.cardinal_mem))
  have comp := broad.retarget_l fq
  have gInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g T κ := by
    refine ⟨fn0_function_l (ZF.modelsKP Z) comp.1, ?_⟩
    intro a b z haz hbz
    obtain_dep ⟨i, hai, hiz⟩ := (comp.entry_l ff fq).mp haz
    obtain_dep ⟨j, hbj, hjz⟩ := (comp.entry_l ff fq).mp hbz
    have eq := qInj.2 i j z hiz hjz
    exact fInj.2 a b j (eq ▸ hai) hbj
  have hTY := (js_phalanx_small_transitive_cover_l Z source target subsets ord trans hTX hg.1 gInj).1
  exact target.transitive T hTY x hxT

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
