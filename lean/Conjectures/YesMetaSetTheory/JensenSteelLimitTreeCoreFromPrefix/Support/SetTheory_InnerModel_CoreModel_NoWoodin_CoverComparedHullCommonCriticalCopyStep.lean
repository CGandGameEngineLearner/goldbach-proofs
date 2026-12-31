import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullCriticalCopyAlignment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceProjection

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_cover_common_critical_shift_function_d
    (D σ f f' : M.Domain) : Prop where
  forward : ∀ i x, M.mem i D → Rd_entry_d i x f →
    ∃ x', Rd_entry_d x x' σ ∧ Rd_entry_d i x' f'
  backward : ∀ i x', M.mem i D → Rd_entry_d i x' f' →
    ∃ x, Rd_entry_d x x' σ ∧ Rd_entry_d i x f

theoremₛ js_cover_common_critical_space_and_supports_fixed_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (hnω : M.mem n ω)
    (hD : M.mem D OwnerX)
    (space : Ep_space_d κ n D) :
    Rd_entry_d D D π ∧
      (∀ i, M.mem i D → Rd_entry_d i i π) ∧
      ∀ A, M.mem A OwnerX → M.MemberSubset A D → Rd_entry_d A A π := by
  have hκ : Rd_entry_d κ κ π := critical.fixed κ κBelowHigh
  have hκX : M.mem κ OwnerX := map.1.1.input_mem_of_pairMember hκ
  have letters : ∀ x, M.mem x κ → Rd_entry_d x x π :=
    fun x hx => critical.fixed x (critical.ordinal.transitive κ κBelowHigh x hx)
  obtain_dep ⟨E, hE, fseq⟩ := (owner.sequences_l (ZF.modelsKP Z)).1 κ hκX
  obtain_dep ⟨hEπ, fixedMembers⟩ :=
    map.fixed_fseq_l Z owner.omega owner.transitive targetTransitive ownerModel targetModel
      owner.omega_mem hκ letters hE fseq
  have subDE : M.MemberSubset D E := by
    intro i hi
    exact (fseq i).mpr ⟨n, hnω, fn0_function_l (ZF.modelsKP Z) ((space i).mp hi)⟩
  have hDπ : Rd_entry_d D D π :=
    map.fixed_subset_l Z owner.omega owner.transitive targetTransitive ownerModel targetModel
      hEπ fixedMembers hD subDE
  refine ⟨hDπ, fun i hi => fixedMembers i (subDE i hi), ?_⟩
  intro A hA subAD
  exact map.fixed_subset_l Z owner.omega owner.transitive targetTransitive ownerModel targetModel
    hDπ (fun i hi => fixedMembers i (subDE i hi)) hA subAD

theoremₛ js_cover_common_critical_repr_eq_l
    {ω κ μ K K' OwnerK OwnerX OwnerR c d OwnerY OwnerS π high highImage
      L L' X R Y S F F' J O Zg A p T V q C W J' O' Zg' A' p' T' V' q' C' W'
      a a' n D f g f' g' E H E' H' U U' N N' σ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ OwnerK OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hXOwner : M.mem X OwnerX)
    (family : Em_source_d ω κ L X F)
    (family' : Em_source_d ω κ L' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O Zg A p T V)
    (limit : Di_limit_d A p T V q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L' Y S F' J' O' Zg' A' p' T' V')
    (limit' : Di_limit_d A' p' T' V' q' C' W')
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (ha : Fn0_d n L a) (ha' : Fn0_d n L' a')
    (haU : Rd_entry_d a U F) (haU' : Rd_entry_d a' U' F')
    (hUU' : Rd_entry_d U U' π)
    (hf : Ep_fun_d κ X n f) (hg : Ep_fun_d κ X n g)
    (hf' : Ep_fun_d κ Y n f') (hg' : Ep_fun_d κ Y n g')
    (he : Ep_repr_d q a f E) (hh : Ep_repr_d q a g H)
    (he' : Ep_repr_d q' a' f' E') (hh' : Ep_repr_d q' a' g' H')
    (hσ : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) σ N N')
    (shiftF : Js_cover_common_critical_shift_function_d D σ f f')
    (shiftG : Js_cover_common_critical_shift_function_d D σ g g') :
    E = H ↔ E' = H' := by
  have hDX : M.mem D X := source.space_mem_l Z hnω hD
  have hDY : M.mem D Y := target.space_mem_l Z hnω hD
  have fnF := hf.at_l Z.1 hD
  have fnF' := hf'.at_l Z.1 hD
  have ultra := family.at_l Z.1 haU ha hD
  have ultra' := family'.at_l Z.1 haU' ha' hD
  have hfX : M.mem f X := (he.source_l Z family system limit).1
  have hgX : M.mem g X := (hh.source_l Z family system limit).1
  have hf'Y : M.mem f' Y := (he'.source_l Z family' system' limit').1
  have hg'Y : M.mem g' Y := (hh'.source_l Z family' system' limit').1
  obtain_dep ⟨cx, mx⟩ := source.code
  obtain_dep ⟨cy, my⟩ := target.code
  obtain_dep ⟨B, hBX, readB⟩ :=
    sc_equalizer_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive mx source.theory hDX
      (sc_function_domain_l (source.algebra_l (ZF.modelsKP Z)) hfX fnF) hgX
  obtain_dep ⟨B', hB'Y, readB'⟩ :=
    sc_equalizer_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega target.transitive my target.theory hDY
      (sc_function_domain_l (target.algebra_l (ZF.modelsKP Z)) hf'Y fnF') hg'Y
  have same : B = B' := Z.1.eq_of_same_members B B' (fun i => by
    refine (readB i).trans (Iff.trans ?_ (readB' i).symm)
    constructor
    · rintro ⟨hi, x, _, hif, hig⟩
      obtain_dep ⟨y, hxy, hif'⟩ := shiftF.forward i x hi hif
      obtain_dep ⟨z, hxz, hig'⟩ := shiftG.forward i x hi hig
      have yz : y = z := hσ.1.1.2 x y z hxy hxz
      exact ⟨hi, y, (fnF'.bound_l hif').2, hif', yz.symm ▸ hig'⟩
    · rintro ⟨hi, y, _, hif', hig'⟩
      obtain_dep ⟨x, hxy, hif⟩ := shiftF.backward i y hi hif'
      obtain_dep ⟨z, hzy, hig⟩ := shiftG.backward i y hi hig'
      have xz : x = z := hσ.2 x z y hxy hzy
      exact ⟨hi, x, (fnF.bound_l hif).2, hif, xz.symm ▸ hig⟩)
  have subB : M.MemberSubset B D := fun v hv => ((readB v).mp hv).1
  have subB' : M.MemberSubset B' D := fun v hv => ((readB' v).mp hv).1
  have fixed := js_cover_common_critical_space_and_supports_fixed_l Z owner targetTransitive
    ownerModel targetModel compare critical κBelowHigh hnω
    (owner.transitive X hXOwner D hDX) hD
  have hBB : Rd_entry_d B B π :=
    fixed.2.2 B (owner.transitive X hXOwner B hBX) subB
  have measure : M.mem B U ↔ M.mem B' U' := by
    have transfer := Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega ownerModel targetModel compare hBB hUU'
    exact transfer.trans (congrArg (fun A => M.mem A U') same).to_iff
  have left : Rp_eq_d X U f g ↔ M.mem B U := by
    constructor
    · rintro ⟨C, hCU, agree⟩
      exact ultra.upward C B hCU hBX subB
        (fun v hv => (readB v).mpr ⟨ultra.base.bounds C hCU v hv, agree v hv⟩)
    · intro hBU
      exact ⟨B, hBU, fun v hv => ((readB v).mp hv).2⟩
  have right : M.mem B' U' ↔ Rp_eq_d Y U' f' g' := by
    constructor
    · intro hB'U'
      exact ⟨B', hB'U', fun v hv => ((readB' v).mp hv).2⟩
    · rintro ⟨C, hCU', agree⟩
      exact ultra'.upward C B' hCU' hB'Y subB'
        (fun v hv => (readB' v).mpr ⟨ultra'.base.bounds C hCU' v hv, agree v hv⟩)
  have atoms := ep_repr_atoms_l Z family system limit haU he hh
  have atoms' := ep_repr_atoms_l Z family' system' limit' haU' he' hh'
  exact atoms.1.trans (left.trans (measure.trans (right.trans atoms'.1.symm)))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
