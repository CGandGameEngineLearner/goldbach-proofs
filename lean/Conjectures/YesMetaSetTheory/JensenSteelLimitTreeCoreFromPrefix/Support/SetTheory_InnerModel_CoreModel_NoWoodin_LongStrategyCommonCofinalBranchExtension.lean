import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseCommonStageTransport


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Two real codes of the same tree, with a cofinal stage graph on the first and cofinally many common
nodes have the same branch downward closure.  The
proof reconstructs both branches from their selected predecessor cones and
transports those cones through the common original stage values.  In
particular, no equality of the two input branches and no equality of their
bare enumeration indices is assumed. -/
theoremₛ lcrt_common_cofinal_stage_branch_extension_l
    {ω U H T Q G E₁ E₂ W₁ W₂ Code₁ Code₂ C₁ C₂ Stages B₁ B₂ : M.Domain}
    {tag₁ tag₂ : Fin 5 → M.Domain}
    (hw : M.IsOmega ω) (omegaLimit : M.IsLimitOrdinal ω)
    (real₁ : Lcrt_tree_real_d Z ω U H T Q G E₁ W₁ Code₁ C₁ tag₁)
    (real₂ : Lcrt_tree_real_d Z ω U H T Q G E₂ W₂ Code₂ C₂ tag₂)
    (order : It_order_d H T)
    (branch₁ : It_branch_d H T B₁)
    (branch₂ : It_branch_d H T B₂)
    (stages : M.MemberSubset H U)
    (stageEnum : Fn0_d ω H Stages)
    (stageOnBranch₁ : ∀ a y, Rd_entry_d a y Stages → M.mem y B₁)
    (overlap : ∀ p, M.mem p H →
      ∃ q, M.mem q B₁ ∧ M.mem q B₂ ∧ M.mem p q)
    (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) Stages ω U) :
    ∃ Idx₁ Idx₂ Decoded₁ Decoded₂,
      Lcrt_stage_selection_d Z ω E₁ Stages Idx₁ ∧
      Lcrt_stage_selection_d Z ω E₂ Stages Idx₂ ∧
      (∀ a i j x, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ →
        Rd_entry_d i x E₁ → Rd_entry_d j x E₂) ∧
      (∀ a i j x, Rd_entry_d a i Idx₁ → Rd_entry_d a j Idx₂ →
        Rd_entry_d j x E₂ → Rd_entry_d i x E₁) ∧
      (∀ n, M.mem n ω →
        Lcrt_stage_selection_prefix_bits_d n ω E₁ Code₁ C₁ Idx₁ tag₁ ∧
        Lcrt_stage_selection_prefix_bits_d n ω E₂ Code₂ C₂ Idx₂ tag₂) ∧
      It_branch_d H T Decoded₁ ∧ It_branch_d H T Decoded₂ ∧
      (∀ p, M.mem p Decoded₁ ↔ M.mem p B₁) ∧
      (∀ p, M.mem p Decoded₂ ↔ M.mem p B₂) ∧
      (∀ p, M.mem p Decoded₁ ↔ M.mem p Decoded₂) ∧
      (∀ p, M.mem p B₁ ↔ M.mem p B₂) ∧
      (∀ p, M.mem p Decoded₁ ↔ Lcrt_stage_predecessor_d ω Idx₁ E₁ T p) ∧
      (∀ p, M.mem p Decoded₂ ↔ Lcrt_stage_predecessor_d ω Idx₂ E₂ T p) ∧
      (∀ p, M.mem p B₁ → ∃ a i x, M.mem a ω ∧
        Rd_entry_d a i Idx₁ ∧ Rd_entry_d i x E₁ ∧ Rd_entry_d p x T) ∧
      (∀ p, M.mem p B₂ → ∃ a i x, M.mem a ω ∧
        Rd_entry_d a i Idx₂ ∧ Rd_entry_d i x E₂ ∧ Rd_entry_d p x T) := by
  have stageOnBranch₂ (a y : M.Domain) (row : Rd_entry_d a y Stages) :
      M.mem y B₂ := by
    have hy := stageOnBranch₁ a y row
    have hyH := branch₁.subset y hy
    obtain_dep ⟨q, hq₁, hq₂, hyq⟩ := overlap y hyH
    rcases branch₁.chain y q hy hq₁ with edge | reversed
    · exact branch₂.down y q edge hq₂
    · rcases order.forward q y reversed with eq | hqy
      · exact eq ▸ hq₂
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) y
          ((order.ordinal.mem hyH).transitive q hqy y hyq)).elim
  obtain_dep ⟨Idx₁, Decoded₁, sel₁, bits₁, decodedBranch₁, same₁, pred₁⟩ :=
    lcrt_selected_branch_reconstruction_of_cofinal_stages_l Z hw omegaLimit
      real₁ order branch₁ stages stageEnum stageOnBranch₁ cofinal
  obtain_dep ⟨Idx₂, Decoded₂, sel₂, bits₂, decodedBranch₂, same₂, pred₂⟩ :=
    lcrt_selected_branch_reconstruction_of_cofinal_stages_l Z hw omegaLimit
      real₂ order branch₂ stages stageEnum stageOnBranch₂ cofinal
  obtain_dep ⟨aligned, alignedBack, cones⟩ :=
    lcrt_stage_selection_transport_l Z real₁ real₂ stageEnum sel₁ sel₂
  have decodedSame p : M.mem p Decoded₁ ↔ M.mem p Decoded₂ :=
    (pred₁ p).trans ((cones p).trans (pred₂ p).symm)
  have branchesSame p : M.mem p B₁ ↔ M.mem p B₂ :=
    (same₁ p).symm.trans ((decodedSame p).trans (same₂ p))
  have witness₁ p (hp : M.mem p B₁) :
      ∃ a i x, M.mem a ω ∧ Rd_entry_d a i Idx₁ ∧
        Rd_entry_d i x E₁ ∧ Rd_entry_d p x T := by
    obtain_dep ⟨a, ha, i, x, hai, hix, hpx⟩ :=
      (pred₁ p).mp ((same₁ p).mpr hp)
    exact ⟨a, i, x, ha, hai, hix, hpx⟩
  have witness₂ p (hp : M.mem p B₂) :
      ∃ a i x, M.mem a ω ∧ Rd_entry_d a i Idx₂ ∧
        Rd_entry_d i x E₂ ∧ Rd_entry_d p x T := by
    obtain_dep ⟨a, ha, i, x, hai, hix, hpx⟩ :=
      (pred₂ p).mp ((same₂ p).mpr hp)
    exact ⟨a, i, x, ha, hai, hix, hpx⟩
  exact ⟨Idx₁, Idx₂, Decoded₁, Decoded₂, sel₁, sel₂,
    aligned, alignedBack, fun n hn => ⟨bits₁ n hn, bits₂ n hn⟩,
    decodedBranch₁, decodedBranch₂, same₁, same₂,
    decodedSame, branchesSame, pred₁, pred₂, witness₁, witness₂⟩

/-- Addressed map bits at the same original key and map value agree across the
two real codes.  Reading either positive bit therefore produces the same old
graph witness `It_map_d G s t f`; the two codes need not assign the same bare
number to the key or to the map value. -/
theoremₛ lcrt_common_stage_indexed_map_transport_l
    {ω U H T Q G E₁ E₂ W₁ W₂ Code₁ Code₂ C₁ C₂ : M.Domain}
    {tag₁ tag₂ : Fin 5 → M.Domain}
    (real₁ : Lcrt_tree_real_d Z ω U H T Q G E₁ W₁ Code₁ C₁ tag₁)
    (real₂ : Lcrt_tree_real_d Z ω U H T Q G E₂ W₂ Code₂ C₂ tag₂)
    {i j i' j' k k' p s t f : M.Domain}
    (addr₁ : Lcrt_address_d Code₁ (tag₁ 3) i j k)
    (addr₂ : Lcrt_address_d Code₂ (tag₂ 3) i' j' k')
    (ep₁ : Rd_entry_d i p E₁) (ef₁ : Rd_entry_d j f E₁)
    (ep₂ : Rd_entry_d i' p E₂) (ef₂ : Rd_entry_d j' f E₂)
    (hp : KPair_d M p s t) :
    (M.mem k C₁ ↔ It_map_d G s t f) ∧
    (M.mem k' C₂ ↔ It_map_d G s t f) ∧
    (M.mem k C₁ ↔ M.mem k' C₂) := by
  have read₁ := (real₁.indexed_map_read_l Z addr₁ ep₁ ef₁ hp).1
  have read₂ := (real₂.indexed_map_read_l Z addr₂ ep₂ ef₂ hp).1
  exact ⟨read₁, read₂, read₁.trans read₂.symm⟩

/-- A native tree edge yields one actual old graph map row and positive map
bits in both real codes.  The key pair and the map value are chosen from the
first code and then identified in the second code by pair and map uniqueness,
not by equality of enumeration numbers. -/
theoremₛ lcrt_common_stage_map_entry_bits_l
    {ω U H T Q G E₁ E₂ W₁ W₂ Code₁ Code₂ C₁ C₂ : M.Domain}
    {tag₁ tag₂ : Fin 5 → M.Domain}
    (real₁ : Lcrt_tree_real_d Z ω U H T Q G E₁ W₁ Code₁ C₁ tag₁)
    (real₂ : Lcrt_tree_real_d Z ω U H T Q G E₂ W₂ Code₂ C₂ tag₂)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω H T Q G)
    (keys : M.MemberSubset T U)
    (maps : ∀ p f, Rd_entry_d p f G → M.mem f U)
    {s t : M.Domain} (edge : Rd_entry_d s t T) :
    ∃ p f i j i' j' k k',
      KPair_d M p s t ∧
      Rd_entry_d i p E₁ ∧ Rd_entry_d j f E₁ ∧
      Rd_entry_d i' p E₂ ∧ Rd_entry_d j' f E₂ ∧
      Lcrt_address_d Code₁ (tag₁ 3) i j k ∧
      Lcrt_address_d Code₂ (tag₂ 3) i' j' k' ∧
      M.mem k C₁ ∧ M.mem k' C₂ ∧ It_map_d G s t f := by
  obtain_dep ⟨p₁, f₁, i, j, k, hp₁, hi, hj, addr₁, bit₁, map₁⟩ :=
    real₁.map_bit_of_tree_edge_l Z diagram keys maps edge
  obtain_dep ⟨p₂, f₂, i', j', k', hp₂, hi', hj', addr₂, bit₂, map₂⟩ :=
    real₂.map_bit_of_tree_edge_l Z diagram keys maps edge
  have hp : p₁ = p₂ := kpair_unique_l M Z.1 hp₁ hp₂
  have hf : f₁ = f₂ := diagram.map_unique_l Z map₁ map₂
  subst p₂
  subst f₂
  exact ⟨p₁, f₁, i, j, i', j', k, k', hp₁, hi, hj, hi', hj',
    addr₁, addr₂, bit₁, bit₂, map₁⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
