import Conjectures.YesMetaSetTheory.JensenSteelSourceLocalLowEnumeration.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseBranchStageGeometry


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Cofinality gives an eventual edge from a genuine branch member to every
later value of the internal stage enumeration.  No assertion is made about
arbitrary enumerated points outside the branch. -/
theoremₛ lcrt_branch_eventual_edge_of_cofinal_stages_l
    {ω U H T Stages B : M.Domain}
    (order : It_order_d H T)
    (branch : It_branch_d H T B)
    (stages : M.MemberSubset H U)
    (stageEnum : Fn0_d ω H Stages)
    (stageOnBranch : ∀ n v, Rd_entry_d n v Stages → M.mem v B)
    (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) Stages ω U) :
    ∀ x, M.mem x B → ∃ cutoff, M.mem cutoff U ∧
      ∀ b z, Rd_entry_d b z Stages → M.mem cutoff z → Rd_entry_d x z T := by
  intro x hxB
  have hxU : M.mem x U := stages x (branch.subset x hxB)
  obtain_dep ⟨Range, rangeS, unionS⟩ := cofinal.isLimit.2.2
  obtain_dep ⟨cutoff, cutoffRange, hxCutoff⟩ := (unionS x).mp hxU
  obtain_dep ⟨a, ha⟩ := (rangeS cutoff).mp cutoffRange
  have cutoffH : M.mem cutoff H := (stageEnum.bound_l ha).2
  have cutoffU : M.mem cutoff U := stages cutoff cutoffH
  have cutoffB : M.mem cutoff B := stageOnBranch a cutoff ha
  have hxCutoffT : Rd_entry_d x cutoff T :=
    It_branch_d.forward_l order branch hxB cutoffB (Or.inr hxCutoff)
  refine ⟨cutoff, cutoffU, ?_⟩
  intro b z hbz hcutoffZ
  have hzB : M.mem z B := stageOnBranch b z hbz
  have hcutoffZT : Rd_entry_d cutoff z T :=
    It_branch_d.forward_l order branch cutoffB hzB (Or.inr hcutoffZ)
  exact order.trans x cutoff z hxCutoffT hcutoffZT

/-- The actual least enumeration index of every value of the internal stage
enumeration, together with the selected value and its leastness certificate. -/
structure Lcrt_stage_selection_d (Z : M.Models ZF) (ω E Stages Idx : M.Domain) : Prop where
  function : Fn0_d ω ω Idx
  value : ∀ n i, Rd_entry_d n i Idx →
    ∃ x, Rd_entry_d n x Stages ∧ Rd_entry_d i x E
  least : ∀ n i x, Rd_entry_d n i Idx → Rd_entry_d n x Stages →
    ∀ j, M.mem j ω → Rd_entry_d j x E → i = j ∨ M.mem i j

/-- Least-index selection for the internal stage graph.  The enumeration may
be noninjective on the original carrier; leastness is taken inside internal
omega for each actual stage value. -/
theoremₛ lcrt_stage_selection_exists_l
    {ω U H T Q G E W Code C Stages : M.Domain} {tag : Fin 5 → M.Domain}
    (hw : M.IsOmega ω)
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (stages : M.MemberSubset H U)
    (stageEnum : Fn0_d ω H Stages) :
    ∃ Idx, Lcrt_stage_selection_d Z ω E Stages Idx := by
  obtain_dep ⟨Sel, least⟩ :=
    lcrt_least_index_exists_l Z hw real.enumeration real.onto
  obtainₛ Idx, raw, read := ⟪n ∈ ω ↦ i ∈ ω |
    ∃ x, rd_entry0_sat_l(n, x, Stages) ∧ rd_entry0_sat_l(x, i, Sel)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro n hn
    obtain_dep ⟨x, _, hnx⟩ := stageEnum.2.1 n hn
    obtain_dep ⟨i, _, hxi⟩ := least.function.2.1 x
      (stages x (stageEnum.bound_l hnx).2)
    exact ⟨i, x, hnx, hxi⟩
  case unique =>
    intro n hn i j hi hj
    obtain_dep ⟨x, hnx, hxi⟩ := hi
    obtain_dep ⟨y, hny, hyj⟩ := hj
    have hxy : x = y :=
      (fn0_function_l (ZF.modelsKP Z) stageEnum).1.2 n x y hnx hny
    subst y
    exact (fn0_function_l (ZF.modelsKP Z) least.function).1.2 x i j hxi hyj
  case bound =>
    intro n i hn hi
    obtain_dep ⟨x, _, hxi⟩ := hi
    exact (least.function.bound_l hxi).2
  have idxFn : Fn0_d ω ω Idx := fn0_of_function_l (ZF.modelsKP Z) raw
  have idxSpec n i : Rd_entry_d n i Idx ↔ M.mem n ω ∧
      ∃ x, Rd_entry_d n x Stages ∧ Rd_entry_d x i Sel := by
    exact read n i
  refine ⟨Idx, idxFn, ?_, ?_⟩
  · intro n i hni
    obtain_dep ⟨_, x, hnx, hxi⟩ := (idxSpec n i).mp hni
    exact ⟨x, hnx, least.value x i hxi⟩
  · intro n i x hni hnx j hj hjx
    obtain_dep ⟨_, y, hny, hyi⟩ := (idxSpec n i).mp hni
    have hyx : y = x :=
      (fn0_function_l (ZF.modelsKP Z) stageEnum).1.2 n y x hny hnx
    subst y
    exact least.least x i hyi j hj hjx

/-- The exact tagged-tree approximation on every finite initialSegment, restricted to
pairs of actual selected stages. -/
def Lcrt_stage_selection_prefix_bits_d (n ω E Code C Idx : M.Domain)
    (tag : Fin 5 → M.Domain) : Prop :=
  ∀ a b i j x y, M.mem a n → M.mem b n → M.mem a b →
    Rd_entry_d a i Idx → Rd_entry_d b j Idx →
    Rd_entry_d i x E → Rd_entry_d j y E →
    Lcrt_stage_bit_d ω E Code C tag i j x y

/-- Ordered internal stages and the exact tree-read field yield the positive
tagged bit for every earlier/later selected pair in every finite initialSegment. -/
theoremₛ lcrt_stage_selection_prefix_bits_l
    {ω U H T Q G E W Code C Stages Idx : M.Domain} {tag : Fin 5 → M.Domain}
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (stageEdges : ∀ a b x y, M.mem a b →
      Rd_entry_d a x Stages → Rd_entry_d b y Stages → Rd_entry_d x y T)
    (selection : Lcrt_stage_selection_d Z ω E Stages Idx) :
    ∀ n, M.mem n ω →
      Lcrt_stage_selection_prefix_bits_d n ω E Code C Idx tag := by
  intro n hn a b i j x y ha hb hab hai hbj hix hjy
  obtain_dep ⟨d, had, hid⟩ := selection.value a i hai
  obtain_dep ⟨e, hbe, hje⟩ := selection.value b j hbj
  have hdx : d = x :=
    (fn0_function_l (ZF.modelsKP Z) real.enumeration).1.2 i d x hid hix
  have hey : e = y :=
    (fn0_function_l (ZF.modelsKP Z) real.enumeration).1.2 j e y hje hjy
  have edge : Rd_entry_d x y T := by
    have h := stageEdges a b d e hab had hbe
    simpa only [hdx, hey] using h
  obtain_dep ⟨key, hkey, address⟩ := real.numbering.address_l Z (real.tag_mem 1)
    (selection.function.bound_l hai).2 (selection.function.bound_l hbj).2
  exact ⟨hix, hjy, key, hkey, address, (real.tree_read address hix hjy).mpr edge⟩

/-- A single actual branch reconstructs its decoded predecessor cone.  Only
values of the cofinal internal stage sequence are assumed to lie on the
branch; arbitrary points of the collapse enumeration are not. -/
theoremₛ lcrt_selected_branch_reconstruction_of_cofinal_stages_l
    {ω U H T Q G E W Code C Stages B : M.Domain} {tag : Fin 5 → M.Domain}
    (hw : M.IsOmega ω) (omegaLimit : M.IsLimitOrdinal ω)
    (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (order : It_order_d H T)
    (branch : It_branch_d H T B)
    (stages : M.MemberSubset H U)
    (stageEnum : Fn0_d ω H Stages)
    (stageOnBranch : ∀ n v, Rd_entry_d n v Stages → M.mem v B)
    (cofinal : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) Stages ω U) :
    ∃ Idx Decoded, Lcrt_stage_selection_d Z ω E Stages Idx ∧
      (∀ n, M.mem n ω →
        Lcrt_stage_selection_prefix_bits_d n ω E Code C Idx tag) ∧
      It_branch_d H T Decoded ∧
      (∀ p, M.mem p Decoded ↔ M.mem p B) ∧
      (∀ p, M.mem p Decoded ↔ Lcrt_stage_predecessor_d ω Idx E T p) := by
  obtain_dep ⟨Idx, selection⟩ :=
    lcrt_stage_selection_exists_l Z hw real stages stageEnum
  have stageEdges a b x y (hab : M.mem a b)
      (hax : Rd_entry_d a x Stages) (hby : Rd_entry_d b y Stages) :
      Rd_entry_d x y T := by
    have hxy : M.mem x y := cofinal.isIncreasing.2
      a (stageEnum.bound_l hax).1 b (stageEnum.bound_l hby).1 hab x y hax hby
    exact It_branch_d.forward_l order branch
      (stageOnBranch a x hax) (stageOnBranch b y hby) (Or.inr hxy)
  have prefixBits := lcrt_stage_selection_prefix_bits_l Z real stageEdges selection
  obtainₛ Decoded, decodedMem := ⟪p ∈ H | Lcrt_stage_predecessor_d(ω, Idx, E, T, p)⟫ via Z
  have predecessor p : M.mem p Decoded ↔ Lcrt_stage_predecessor_d ω Idx E T p := by
    refine (decodedMem p).trans ⟨And.right, ?_⟩
    intro h
    obtain_dep ⟨a, ha, i, x, hai, hix, hpx⟩ := h
    exact ⟨(order.bound p x hpx).1, a, ha, i, x, hai, hix, hpx⟩
  have selectedOnBranch a i x (hai : Rd_entry_d a i Idx) (hix : Rd_entry_d i x E) :
      M.mem x B := by
    obtain_dep ⟨d, had, hid⟩ := selection.value a i hai
    have hdx : d = x :=
      (fn0_function_l (ZF.modelsKP Z) real.enumeration).1.2 i d x hid hix
    exact hdx ▸ stageOnBranch a d had
  have coneSubset p (hp : M.mem p Decoded) : M.mem p B := by
    obtain_dep ⟨a, ha, i, x, hai, hix, hpx⟩ := (predecessor p).mp hp
    exact branch.down p x hpx (selectedOnBranch a i x hai hix)
  have eventualEdge := lcrt_branch_eventual_edge_of_cofinal_stages_l
    Z order branch stages stageEnum stageOnBranch cofinal
  have branchSubset p (hp : M.mem p B) : M.mem p Decoded := by
    obtain_dep ⟨cutoff, hcutoffU, edges⟩ := eventualEdge p hp
    obtain_dep ⟨Range, rangeS, unionS⟩ := cofinal.isLimit.2.2
    obtain_dep ⟨x, hxRange, hcutoffX⟩ := (unionS cutoff).mp hcutoffU
    obtain_dep ⟨a, hax⟩ := (rangeS x).mp hxRange
    have haω : M.mem a ω := (stageEnum.bound_l hax).1
    have hpX : Rd_entry_d p x T := edges a x hax hcutoffX
    obtain_dep ⟨i, _, hai⟩ := selection.function.2.1 a haω
    obtain_dep ⟨y, hay, hiy⟩ := selection.value a i hai
    have hxy : x = y :=
      (fn0_function_l (ZF.modelsKP Z) stageEnum).1.2 a x y hax hay
    subst y
    exact (predecessor p).mpr ⟨a, haω, i, x, hai, hiy, hpX⟩
  have same p : M.mem p Decoded ↔ M.mem p B :=
    ⟨coneSubset p, branchSubset p⟩
  have compatible {a b i j x y : M.Domain} (hb : M.mem b ω)
      (hab : M.mem a b) (hai : Rd_entry_d a i Idx) (hbj : Rd_entry_d b j Idx)
      (hix : Rd_entry_d i x E) (hjy : Rd_entry_d j y E) :
      Rd_entry_d x y T := by
    obtain_dep ⟨n, hn, hbn⟩ := omegaLimit.2.2 b hb
    have han : M.mem a n := (omegaLimit.1.mem hn).transitive b hbn a hab
    exact Lcrt_stage_bit_d.tree_l Z real
      (prefixBits n hn a b i j x y han hbn hab hai hbj hix hjy)
  have subset : M.MemberSubset Decoded H := by
    intro p hp
    exact branch.subset p ((same p).mp hp)
  have chain : ∀ p q, M.mem p Decoded → M.mem q Decoded →
      Rd_entry_d p q T ∨ Rd_entry_d q p T := by
    intro p q hp hq
    obtain_dep ⟨a, ha, i, x, hai, hix, hpx⟩ := (predecessor p).mp hp
    obtain_dep ⟨b, hb, j, y, hbj, hjy, hqy⟩ := (predecessor q).mp hq
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z)
        (omegaLimit.1.mem ha) (omegaLimit.1.mem hb) with rfl | hab | hba
    · have hij : i = j :=
        (fn0_function_l (ZF.modelsKP Z) selection.function).1.2 a i j hai hbj
      subst j
      have hxy : x = y :=
        (fn0_function_l (ZF.modelsKP Z) real.enumeration).1.2 i x y hix hjy
      subst y
      exact order.chain p q x hpx hqy
    · exact order.chain p q y
        (order.trans p x y hpx (compatible hb hab hai hbj hix hjy)) hqy
    · exact order.chain p q x hpx
        (order.trans q y x hqy (compatible ha hba hbj hai hjy hix))
  have down : ∀ p q, Rd_entry_d p q T → M.mem q Decoded → M.mem p Decoded := by
    intro p q hpq hq
    obtain_dep ⟨a, ha, i, x, hai, hix, hqx⟩ := (predecessor q).mp hq
    exact (predecessor p).mpr ⟨a, ha, i, x, hai, hix, order.trans p q x hpq hqx⟩
  have cofinalDecoded : ∀ p, M.mem p H →
      ∃ q, M.mem q Decoded ∧ (p = q ∨ M.mem p q) := by
    intro p hp
    obtain_dep ⟨q, hq, hpq⟩ := branch.cofinal p hp
    exact ⟨q, (same q).mpr hq, hpq⟩
  exact ⟨Idx, Decoded, selection, prefixBits, ⟨subset, chain, down, cofinalDecoded⟩,
    same, predecessor⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
