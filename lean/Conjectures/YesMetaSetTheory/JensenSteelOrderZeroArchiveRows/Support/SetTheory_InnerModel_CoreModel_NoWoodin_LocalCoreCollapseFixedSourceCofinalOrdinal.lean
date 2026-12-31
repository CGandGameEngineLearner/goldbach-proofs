import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreThickInternalOrdinalCofinalSequence


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u

variable {M : Structure.{u}}

section FixedSourceCofinalOrdinal

variable (V : M.Models ZFC)

/-- The actual inverse collapse fixes the ordinal segment covered by its
uncollapsed hull. Coverage uses the forward collapse at each hull point. -/
theoremₛ js_local_core_collapse_fixed_below_covered_cut_l
    {ω cut c e X R B R' j Q F : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (cutOrdinal : M.IsOrdinal cut) (lowHull : M.MemberSubset cut Q)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) :
    ∀ x, M.mem x cut → Rd_entry_d x x j := by
  have cover : ∀ x, M.mem x cut → ∃ z, Rd_entry_d z x j := by
    intro x hx
    obtain_dep ⟨b, _, edge⟩ := collapse.function.2.1 x (lowHull x hx)
    exact ⟨b, (reverse x b).mpr edge⟩
  exact (mem_embedding_fixed_l (ZFC.models_zf_l V) trB map.1
    (fun _ _ _ _ a b => Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω target model map a b)
    cutOrdinal.transitive cover).2

/-- Any cofinal graph belonging to the same source model bounds its least
internal cofinal domain. The comparison is independent of background cofinality. -/
theoremₛ js_thick_internal_length_le_cofinal_graph_l
    (Z : M.Models ZF) {B η δ d g : M.Domain}
    (inside : Js_internal_cofinality_d B η δ)
    (ord : M.IsOrdinal d) (gB : M.mem g B) (gCofinal : Js_cofinal_map_d g d δ) :
    η = d ∨ M.mem η d := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) inside.ordinal ord with equal | below | above
  · exact Or.inl equal
  · exact Or.inr below
  · exact (inside.least d g above gB gCofinal).elim

/-- A cofinal graph in the source whose domain lies below the hull's covered
cut gives fixedness of the shortest internal cofinal domain and its indices. -/
theoremₛ js_local_core_collapse_fixed_internal_length_l
    {ω cut c e X R B R' j Q F η δ d g : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (cutOrdinal : M.IsOrdinal cut) (lowHull : M.MemberSubset cut Q)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F)
    (inside : Js_internal_cofinality_d B η δ)
    (dCut : M.mem d cut) (gB : M.mem g B) (gCofinal : Js_cofinal_map_d g d δ) :
    Rd_entry_d η η j ∧ ∀ i, M.mem i η → Rd_entry_d i i j := by
  have fixed := js_local_core_collapse_fixed_below_covered_cut_l V hω trB
    target model map cutOrdinal lowHull collapse reverse
  have ηCut : M.mem η cut := by
    rcases js_thick_internal_length_le_cofinal_graph_l (ZFC.models_zf_l V) inside
      (cutOrdinal.mem dCut) gB gCofinal with equal | below
    · exact equal ▸ dCut
    · exact cutOrdinal.transitive d dCut η below
  exact ⟨fixed η ηCut, fun i hi => fixed i (cutOrdinal.transitive η ηCut i hi)⟩

/-- Produce the internal cofinal sequence and move it through the same
collapse using an actual cofinal graph below the covered cut. The target
ordinal may lie above that cut. -/
theoremₛ js_thick_internal_ordinal_collapsing_acc_of_covered_cut_l
    {ω cut c e X R B R' j Q F η δ d g Γ ΓB : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (cutOrdinal : M.IsOrdinal cut) (lowHull : M.MemberSubset cut Q)
    (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ)
    (nB : Nonempty {value // M.mem value B})
    (pairB : ∀ a b, M.mem a B → M.mem b B →
      ∃ p, M.mem p B ∧ Pair_d M p a b)
    (nativeB : (rt_model_l B nB).Models ZF)
    (δB : M.mem δ B) (hΓB : M.mem ΓB B)
    (inside : Js_internal_cofinality_d B η δ)
    (dCut : M.mem d cut) (gB : M.mem g B) (gCofinal : Js_cofinal_map_d g d δ)
    (acc : Oc_acc_d ΓB δ) :
    ∃ Δ, Rd_entry_d δ Δ j ∧ Oc_acc_d Γ Δ := by
  obtain_dep ⟨s, sB, seq, values⟩ :=
    js_thick_internal_ordinal_sequence_of_graph_l V trB nB pairB nativeB
      inside.member δB hΓB inside acc
  obtain_dep ⟨Δ, _, δj⟩ := map.1.1.2.2 δ δB
  obtain ⟨ηj, fixedIndices⟩ :=
    js_local_core_collapse_fixed_internal_length_l V hω trB target model map
      cutOrdinal lowHull collapse reverse inside dCut gB gCofinal
  exact ⟨Δ, δj, js_thick_internal_ordinal_sequence_collapsing_acc_l V
    hω trB trX target model map image (trB ΓB hΓB) sB seq values δj ηj fixedIndices⟩

end FixedSourceCofinalOrdinal

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
