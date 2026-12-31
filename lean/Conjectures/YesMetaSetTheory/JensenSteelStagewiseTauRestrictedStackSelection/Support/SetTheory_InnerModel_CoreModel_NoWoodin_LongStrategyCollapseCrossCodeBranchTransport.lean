import Conjectures.YesMetaSetTheory.JensenSteelTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseSelectedBranchReconstruction


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Send every occurrence in the first code to the least occurrence of the
same element in the second code. The first enumeration may repeat values. -/
theoremₛ lcrt_cross_code_index_function_l
    {ω U E₁ E₂ : M.Domain} (hw : M.IsOmega ω) (e₁ : Fn0_d ω U E₁)
    (e₂ : Fn0_d ω U E₂) (onto₂ : ∀ x, M.mem x U → ∃ i, Rd_entry_d i x E₂) :
    ∃ S J, Lcrt_least_index_d Z ω U E₂ S ∧ Fn0_d ω ω J ∧
      ∀ i j, Rd_entry_d i j J ↔
        M.mem i ω ∧ ∃ x, Rd_entry_d i x E₁ ∧ Rd_entry_d x j S := by
  obtain_dep ⟨S, least⟩ := lcrt_least_index_exists_l Z hw e₂ onto₂
  obtainₛ J, raw, read := ⟪i ∈ ω ↦ j ∈ ω |
    ∃ x ∈ U, rd_entry0_sat_l(i, x, E₁) ∧ rd_entry0_sat_l(x, j, S)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨x, hx, hix⟩ := e₁.2.1 i hi
    obtain_dep ⟨j, _, hxj⟩ := least.function.2.1 x hx
    exact ⟨j, x, hx, hix, hxj⟩
  case unique =>
    intro i _ j k hj hk
    obtain_dep ⟨x, _, hix, hxj⟩ := hj
    obtain_dep ⟨y, _, hiy, hyk⟩ := hk
    have hxy := (fn0_function_l (ZF.modelsKP Z) e₁).1.2 i x y hix hiy
    subst y
    exact (fn0_function_l (ZF.modelsKP Z) least.function).1.2 x j k hxj hyk
  case bound =>
    intro i j _ h
    obtain_dep ⟨x, _, _, hxj⟩ := h
    exact (least.function.bound_l hxj).2
  refine ⟨S, J, least, fn0_of_function_l (ZF.modelsKP Z) raw, ?_⟩
  intro i j
  refine (read i j).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨x, _, hix, hxj⟩
    exact ⟨x, hix, hxj⟩
  · rintro ⟨x, hix, hxj⟩
    exact ⟨x, (e₁.bound_l hix).2, hix, hxj⟩

/-- The actual index function transports the selected stage indices and
preserves tagged tree edges under the two real codes. -/
theoremₛ lcrt_cross_code_selected_branch_transport_l
    {ω U H T Q G E₁ E₂ W₁ W₂ Code₁ Code₂ C₁ C₂ Stages B : M.Domain}
    {tag₁ tag₂ : Fin 5 → M.Domain}
    (hw : M.IsOmega ω) (omegaLimit : M.IsLimitOrdinal ω)
    (real₁ : Lcrt_tree_real_d Z ω U H T Q G E₁ W₁ Code₁ C₁ tag₁)
    (real₂ : Lcrt_tree_real_d Z ω U H T Q G E₂ W₂ Code₂ C₂ tag₂)
    (order : It_order_d H T) (branch : It_branch_d H T B)
    (stages : M.MemberSubset H U) (stageEnum : Fn0_d ω H Stages)
    (stageOnBranch : ∀ a y, Rd_entry_d a y Stages → M.mem y B)
    (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) Stages ω U) :
    ∃ J Idx₁ Idx₂ Decoded,
      Fn0_d ω ω J ∧ Lcrt_stage_selection_d Z ω E₁ Stages Idx₁ ∧
      Lcrt_stage_selection_d Z ω E₂ Stages Idx₂ ∧
      (∀ a i j, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ → Rd_entry_d i j J) ∧
      (∀ {i j i' j' x y k k'},
        Rd_entry_d i i' J → Rd_entry_d j j' J →
        Rd_entry_d i x E₁ → Rd_entry_d j y E₁ →
        Lcrt_address_d Code₁ (tag₁ 1) i j k →
        Lcrt_address_d Code₂ (tag₂ 1) i' j' k' →
        (M.mem k C₁ ↔ M.mem k' C₂)) ∧
      (∀ n, M.mem n ω → Lcrt_stage_selection_prefix_bits_d n ω E₂ Code₂ C₂ Idx₂ tag₂) ∧
      It_branch_d H T Decoded ∧ (∀ p, M.mem p Decoded ↔ M.mem p B) := by
  obtain_dep ⟨S, J, least, jFn, jRead⟩ :=
    lcrt_cross_code_index_function_l Z hw real₁.enumeration real₂.enumeration real₂.onto
  obtain_dep ⟨Idx₁, sel₁⟩ := lcrt_stage_selection_exists_l Z hw real₁ stages stageEnum
  obtain_dep ⟨Idx₂, Decoded, sel₂, bits, decodedBranch, same, _⟩ :=
    lcrt_selected_branch_reconstruction_of_cofinal_stages_l Z hw omegaLimit
      real₂ order branch stages stageEnum stageOnBranch cofinal
  have transports a i j (hi : Rd_entry_d a i Idx₁) (hj : Rd_entry_d a j Idx₂) :
      Rd_entry_d i j J := by
    obtain_dep ⟨x, hax, hix⟩ := sel₁.value a i hi
    obtain_dep ⟨y, hay, hjy⟩ := sel₂.value a j hj
    have hxy := (fn0_function_l (ZF.modelsKP Z) stageEnum).1.2 a x y hax hay
    subst y
    obtain_dep ⟨k, hkω, hxk⟩ := least.function.2.1 x (real₁.enumeration.bound_l hix).2
    have hjω := (real₂.enumeration.bound_l hjy).1
    have hkj := least.least x k hxk j hjω hjy
    have hjk := sel₂.least a j x hj hax k hkω (least.value x k hxk)
    have eq : k = j := by
      rcases hkj with same | mem
      · exact same
      · rcases hjk with same | reverse
        · exact same.symm
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) k
            (((hw.isOrdinal (ZF.modelsKP Z)).mem hkω).transitive j reverse k mem)).elim
    subst k
    exact (jRead i j).mpr ⟨(real₁.enumeration.bound_l hix).1, x, hix, hxk⟩
  have aligned i j x (hij : Rd_entry_d i j J) (hix : Rd_entry_d i x E₁) :
      Rd_entry_d j x E₂ := by
    obtain_dep ⟨_, y, hiy, hyj⟩ := (jRead i j).mp hij
    have eq := (fn0_function_l (ZF.modelsKP Z) real₁.enumeration).1.2 i y x hiy hix
    exact eq ▸ least.value y j hyj
  refine ⟨J, Idx₁, Idx₂, Decoded, jFn, sel₁, sel₂, transports, ?_, bits, decodedBranch, same⟩
  intro i j i' j' x y k k' hi hj hix hjy addr₁ addr₂
  exact (real₁.tree_read addr₁ hix hjy).trans
    (real₂.tree_read addr₂ (aligned i i' x hi hix) (aligned j j' y hj hjy)).symm

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
