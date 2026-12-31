import Conjectures.YesMetaSetTheory.JensenSteelStagewiseTauRestrictedStackSelection.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseCrossCodeBranchTransport


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A positive tree bit is exactly an edge of the original iteration tree. -/
theoremₛ lcrt_stage_bit_iff_tree_l
    {ω U H T Q G E W Code C : M.Domain} {tag : Fin 5 → M.Domain}
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    {i j x y : M.Domain}
    (hix : Rd_entry_d i x E) (hjy : Rd_entry_d j y E) :
    Lcrt_stage_bit_d ω E Code C tag i j x y ↔ Rd_entry_d x y T := by
  constructor
  · intro bit
    exact Lcrt_stage_bit_d.tree_l Z real bit
  · intro edge
    obtain_dep ⟨key, hkey, address⟩ := real.numbering.address_l Z (real.tag_mem 1)
      (real.enumeration.bound_l hix).1 (real.enumeration.bound_l hjy).1
    exact ⟨hix, hjy, key, hkey, address, (real.tree_read address hix hjy).mpr edge⟩

/-- Tree bits at the same original nodes agree across the two real codes.
No comparison of the two enumeration indices is used. -/
theoremₛ lcrt_common_stage_tree_bit_transport_l
    {ω U H T Q G E₁ E₂ W₁ W₂ Code₁ Code₂ C₁ C₂ : M.Domain}
    {tag₁ tag₂ : Fin 5 → M.Domain}
    (real₁ : Lcrt_tree_real_d Z ω U H T Q G E₁ W₁ Code₁ C₁ tag₁)
    (real₂ : Lcrt_tree_real_d Z ω U H T Q G E₂ W₂ Code₂ C₂ tag₂)
    {i j i' j' x y : M.Domain}
    (hix : Rd_entry_d i x E₁) (hjy : Rd_entry_d j y E₁)
    (hix' : Rd_entry_d i' x E₂) (hjy' : Rd_entry_d j' y E₂) :
    Lcrt_stage_bit_d ω E₁ Code₁ C₁ tag₁ i j x y ↔
      Lcrt_stage_bit_d ω E₂ Code₂ C₂ tag₂ i' j' x y := by
  exact (lcrt_stage_bit_iff_tree_l Z real₁ hix hjy).trans
    (lcrt_stage_bit_iff_tree_l Z real₂ hix' hjy').symm

/-- Two source-internal selections of the same stage graph transport the same
original tree nodes in both directions, and therefore have the same actual
predecessor cone. -/
theoremₛ lcrt_stage_selection_transport_l
    {ω U H T Q G E₁ E₂ W₁ W₂ Code₁ Code₂ C₁ C₂ Stages Idx₁ Idx₂ : M.Domain}
    {tag₁ tag₂ : Fin 5 → M.Domain}
    (real₁ : Lcrt_tree_real_d Z ω U H T Q G E₁ W₁ Code₁ C₁ tag₁)
    (real₂ : Lcrt_tree_real_d Z ω U H T Q G E₂ W₂ Code₂ C₂ tag₂)
    (stageEnum : Fn0_d ω H Stages)
    (sel₁ : Lcrt_stage_selection_d Z ω E₁ Stages Idx₁)
    (sel₂ : Lcrt_stage_selection_d Z ω E₂ Stages Idx₂) :
    (∀ a i j x, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ →
      Rd_entry_d i x E₁ → Rd_entry_d j x E₂) ∧
    (∀ a i j x, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ →
      Rd_entry_d j x E₂ → Rd_entry_d i x E₁) ∧
    (∀ p, Lcrt_stage_predecessor_d ω Idx₁ E₁ T p ↔
      Lcrt_stage_predecessor_d ω Idx₂ E₂ T p) := by
  have aligned a i j x (hai : Rd_entry_d a i Idx₁) (haj : Rd_entry_d a j Idx₂)
      (hix : Rd_entry_d i x E₁) : Rd_entry_d j x E₂ := by
    obtain_dep ⟨d, had, hid⟩ := sel₁.value a i hai
    obtain_dep ⟨e, hae, hje⟩ := sel₂.value a j haj
    have hde : d = e := (fn0_function_l (ZF.modelsKP Z) stageEnum).1.2 a d e had hae
    subst e
    have hdx : d = x := (fn0_function_l (ZF.modelsKP Z) real₁.enumeration).1.2 i d x hid hix
    exact hdx ▸ hje
  have alignedBack a i j x (hai : Rd_entry_d a i Idx₁) (haj : Rd_entry_d a j Idx₂)
      (hjx : Rd_entry_d j x E₂) : Rd_entry_d i x E₁ := by
    obtain_dep ⟨d, had, hid⟩ := sel₁.value a i hai
    obtain_dep ⟨e, hae, hje⟩ := sel₂.value a j haj
    have hde : d = e := (fn0_function_l (ZF.modelsKP Z) stageEnum).1.2 a d e had hae
    subst e
    have hdx : d = x := (fn0_function_l (ZF.modelsKP Z) real₂.enumeration).1.2 j d x hje hjx
    exact hdx ▸ hid
  refine ⟨aligned, alignedBack, ?_⟩
  intro p
  constructor
  · rintro ⟨a, ha, i, x, hai, hix, hpx⟩
    obtain_dep ⟨j, _, haj⟩ := sel₂.function.2.1 a ha
    exact ⟨a, ha, j, x, haj, aligned a i j x hai haj hix, hpx⟩
  · rintro ⟨a, ha, j, x, haj, hjx, hpx⟩
    obtain_dep ⟨i, _, hai⟩ := sel₁.function.2.1 a ha
    exact ⟨a, ha, i, x, hai, alignedBack a i j x hai haj hjx, hpx⟩

/-- Construct the second code's source-internal stage graph and transport
selected indices through the least-occurrence map.  The conclusion includes
bidirectional transport of actual tree nodes and equality of the two actual
predecessor cones, without a branch or cofinality hypothesis. -/
theoremₛ lcrt_common_stage_predecessor_equivalence_l
    {ω U H T Q G E₁ E₂ W₁ W₂ Code₁ Code₂ C₁ C₂ Stages : M.Domain}
    {tag₁ tag₂ : Fin 5 → M.Domain}
    (hw : M.IsOmega ω)
    (real₁ : Lcrt_tree_real_d Z ω U H T Q G E₁ W₁ Code₁ C₁ tag₁)
    (real₂ : Lcrt_tree_real_d Z ω U H T Q G E₂ W₂ Code₂ C₂ tag₂)
    (stages : M.MemberSubset H U)
    (stageEnum : Fn0_d ω H Stages) :
    ∃ J Idx₁ Idx₂,
      Fn0_d ω ω J ∧
      Lcrt_stage_selection_d Z ω E₁ Stages Idx₁ ∧
      Lcrt_stage_selection_d Z ω E₂ Stages Idx₂ ∧
      (∀ a i j, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ → Rd_entry_d i j J) ∧
      (∀ a i j x, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ →
        Rd_entry_d i x E₁ → Rd_entry_d j x E₂) ∧
      (∀ a i j x, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ →
        Rd_entry_d j x E₂ → Rd_entry_d i x E₁) ∧
      (∀ p, Lcrt_stage_predecessor_d ω Idx₁ E₁ T p ↔
        Lcrt_stage_predecessor_d ω Idx₂ E₂ T p) := by
  obtain_dep ⟨S, J, least, jFn, jRead⟩ :=
    lcrt_cross_code_index_function_l Z hw real₁.enumeration real₂.enumeration real₂.onto
  obtain_dep ⟨Idx₁, sel₁⟩ := lcrt_stage_selection_exists_l Z hw real₁ stages stageEnum
  obtain_dep ⟨Idx₂, sel₂⟩ := lcrt_stage_selection_exists_l Z hw real₂ stages stageEnum
  have transports a i j (hi : Rd_entry_d a i Idx₁) (hj : Rd_entry_d a j Idx₂) :
      Rd_entry_d i j J := by
    obtain_dep ⟨x, hax, hix⟩ := sel₁.value a i hi
    obtain_dep ⟨y, hay, hjy⟩ := sel₂.value a j hj
    have hxy : x = y := (fn0_function_l (ZF.modelsKP Z) stageEnum).1.2 a x y hax hay
    subst y
    obtain_dep ⟨k, hkω, hxk⟩ := least.function.2.1 x (real₁.enumeration.bound_l hix).2
    have hjω : M.mem j ω := (real₂.enumeration.bound_l hjy).1
    have hkj : k = j ∨ M.mem k j := least.least x k hxk j hjω hjy
    have hjk : j = k ∨ M.mem j k :=
      sel₂.least a j x hj hax k hkω (least.value x k hxk)
    have eq : k = j := by
      rcases hkj with same | mem
      · exact same
      · rcases hjk with same | reverse
        · exact same.symm
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) k
            (((hw.isOrdinal (ZF.modelsKP Z)).mem hkω).transitive j reverse k mem)).elim
    subst k
    exact (jRead i j).mpr ⟨(real₁.enumeration.bound_l hix).1, x, hix, hxk⟩
  obtain_dep ⟨aligned, alignedBack, cones⟩ :=
    lcrt_stage_selection_transport_l Z real₁ real₂ stageEnum sel₁ sel₂
  exact ⟨J, Idx₁, Idx₂, jFn, sel₁, sel₂, transports, aligned, alignedBack, cones⟩

/-- If the common stage enumeration is ordered in the original tree, both
codes obtain their finite-initialSegment approximations, and every selected pair of
actual nodes has equivalent tree bits. -/
theoremₛ lcrt_common_stage_prefix_transport_l
    {ω U H T Q G E₁ E₂ W₁ W₂ Code₁ Code₂ C₁ C₂ Stages : M.Domain}
    {tag₁ tag₂ : Fin 5 → M.Domain}
    (hw : M.IsOmega ω)
    (real₁ : Lcrt_tree_real_d Z ω U H T Q G E₁ W₁ Code₁ C₁ tag₁)
    (real₂ : Lcrt_tree_real_d Z ω U H T Q G E₂ W₂ Code₂ C₂ tag₂)
    (stages : M.MemberSubset H U)
    (stageEnum : Fn0_d ω H Stages)
    (stageEdges : ∀ a b x y, M.mem a b →
      Rd_entry_d a x Stages → Rd_entry_d b y Stages → Rd_entry_d x y T) :
    ∃ J Idx₁ Idx₂,
      Fn0_d ω ω J ∧
      Lcrt_stage_selection_d Z ω E₁ Stages Idx₁ ∧
      Lcrt_stage_selection_d Z ω E₂ Stages Idx₂ ∧
      (∀ a i j, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ → Rd_entry_d i j J) ∧
      (∀ a i j x, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ →
        Rd_entry_d i x E₁ → Rd_entry_d j x E₂) ∧
      (∀ a i j x, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ →
        Rd_entry_d j x E₂ → Rd_entry_d i x E₁) ∧
      (∀ n, M.mem n ω →
        Lcrt_stage_selection_prefix_bits_d n ω E₁ Code₁ C₁ Idx₁ tag₁ ∧
        Lcrt_stage_selection_prefix_bits_d n ω E₂ Code₂ C₂ Idx₂ tag₂ ∧
        ∀ a b i j i' j' x y, M.mem a n → M.mem b n → M.mem a b →
          Rd_entry_d a i Idx₁ → Rd_entry_d b j Idx₁ →
          Rd_entry_d a i' Idx₂ → Rd_entry_d b j' Idx₂ →
          Rd_entry_d i x E₁ → Rd_entry_d j y E₁ →
          (Lcrt_stage_bit_d ω E₁ Code₁ C₁ tag₁ i j x y ↔
            Lcrt_stage_bit_d ω E₂ Code₂ C₂ tag₂ i' j' x y)) ∧
      (∀ p, Lcrt_stage_predecessor_d ω Idx₁ E₁ T p ↔
        Lcrt_stage_predecessor_d ω Idx₂ E₂ T p) := by
  obtain_dep ⟨J, Idx₁, Idx₂, jFn, sel₁, sel₂, transports, aligned, alignedBack, cones⟩ :=
    lcrt_common_stage_predecessor_equivalence_l Z hw real₁ real₂ stages stageEnum
  have bits₁ := lcrt_stage_selection_prefix_bits_l Z real₁ stageEdges sel₁
  have bits₂ := lcrt_stage_selection_prefix_bits_l Z real₂ stageEdges sel₂
  refine ⟨J, Idx₁, Idx₂, jFn, sel₁, sel₂, transports, aligned, alignedBack, ?_, cones⟩
  intro n hn
  refine ⟨bits₁ n hn, bits₂ n hn, ?_⟩
  intro a b i j i' j' x y _ha _hb _hab hai hbj hai' hbj' hix hjy
  exact lcrt_common_stage_tree_bit_transport_l Z real₁ real₂ hix hjy
    (aligned a i i' x hai hai' hix) (aligned b j j' y hbj hbj' hjy)

/-- Downstream consumer: reconstruct both actual branches from the same
cofinal stage sequence and prove that their decoded sets agree. -/
theoremₛ lcrt_common_stage_decoded_branch_equivalence_l
    {ω U H T Q G E₁ E₂ W₁ W₂ Code₁ Code₂ C₁ C₂ Stages B : M.Domain}
    {tag₁ tag₂ : Fin 5 → M.Domain}
    (hw : M.IsOmega ω) (omegaLimit : M.IsLimitOrdinal ω)
    (real₁ : Lcrt_tree_real_d Z ω U H T Q G E₁ W₁ Code₁ C₁ tag₁)
    (real₂ : Lcrt_tree_real_d Z ω U H T Q G E₂ W₂ Code₂ C₂ tag₂)
    (order : It_order_d H T) (branch : It_branch_d H T B)
    (stages : M.MemberSubset H U) (stageEnum : Fn0_d ω H Stages)
    (stageOnBranch : ∀ a y, Rd_entry_d a y Stages → M.mem y B)
    (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) Stages ω U) :
    ∃ Idx₁ Idx₂ Decoded₁ Decoded₂,
      Lcrt_stage_selection_d Z ω E₁ Stages Idx₁ ∧
      Lcrt_stage_selection_d Z ω E₂ Stages Idx₂ ∧
      (∀ n, M.mem n ω →
        Lcrt_stage_selection_prefix_bits_d n ω E₁ Code₁ C₁ Idx₁ tag₁ ∧
        Lcrt_stage_selection_prefix_bits_d n ω E₂ Code₂ C₂ Idx₂ tag₂) ∧
      It_branch_d H T Decoded₁ ∧ It_branch_d H T Decoded₂ ∧
      (∀ p, M.mem p Decoded₁ ↔ M.mem p Decoded₂) ∧
      (∀ p, M.mem p Decoded₁ ↔ Lcrt_stage_predecessor_d ω Idx₁ E₁ T p) ∧
      (∀ p, M.mem p Decoded₂ ↔ Lcrt_stage_predecessor_d ω Idx₂ E₂ T p) := by
  obtain_dep ⟨Idx₁, Decoded₁, sel₁, bits₁, branch₁, _, pred₁⟩ :=
    lcrt_selected_branch_reconstruction_of_cofinal_stages_l Z hw omegaLimit
      real₁ order branch stages stageEnum stageOnBranch cofinal
  obtain_dep ⟨Idx₂, Decoded₂, sel₂, bits₂, branch₂, _, pred₂⟩ :=
    lcrt_selected_branch_reconstruction_of_cofinal_stages_l Z hw omegaLimit
      real₂ order branch stages stageEnum stageOnBranch cofinal
  obtain_dep ⟨_, _, cones⟩ :=
    lcrt_stage_selection_transport_l Z real₁ real₂ stageEnum sel₁ sel₂
  have same p : M.mem p Decoded₁ ↔ M.mem p Decoded₂ :=
    (pred₁ p).trans ((cones p).trans (pred₂ p).symm)
  exact ⟨Idx₁, Idx₂, Decoded₁, Decoded₂, sel₁, sel₂,
    fun n hn => ⟨bits₁ n hn, bits₂ n hn⟩, branch₁, branch₂, same, pred₁, pred₂⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
