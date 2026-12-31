import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapsingActualInitialCut


/-!
# 规范厚壳对低序数 Skolem 行的捕获

从低于 `κ` 的有限元组唯一确定 `κ` 时，原 Skolem 图包含输出为
`κ` 的实际行。若元组的值都在规范厚壳中，厚壳也包含该输出。
这给出了第 105 轮首个遗漏点处的一项必要条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

section LowRows

variable (Z : M.Models ZF)

/-- 用低于 `κ` 的有限实参在源载体中唯一见证 `κ`。 -/
noncomputable def Js_collapsing_low_jensen_witness_d
    (ω c X u C κ : M.Domain) : Prop :=
  ∃ a i n s, M.mem a C ∧ M.mem i ω ∧ M.mem n ω ∧
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n κ ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X ∧
    M.mem κ X ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s κ ∧
    ∀ y, M.mem y X → Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s y → y = κ

/-- 原 Skolem 图中以低于 `κ` 的有限元组为实参、输出为 `κ` 的实际行。 -/
noncomputable def Js_collapsing_low_graph_row_d
    (ω C S K κ : M.Domain) : Prop :=
  ∃ a i n s t p, M.mem a C ∧ M.mem i ω ∧ M.mem n ω ∧ M.mem s S ∧
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n κ ∧ (kp_pair_l (ZF.modelsKP Z)).Codes t a i ∧ (kp_pair_l (ZF.modelsKP Z)).Codes p t s ∧
    M.PairMember (kp_pair_l (ZF.modelsKP Z)) p κ K

/-- 厚壳封闭性把低阶原图的实际输出带入厚壳。 -/
theoremₛ js_collapsing_low_graph_row_mem_l
    {ω c X u C S T₀ D₀ K₀ T K Q κ : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a x K)
    (closedQ : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω T K Q)
    (belowQ : ∀ α, M.mem α κ → M.mem α Q)
    (row : Js_collapsing_low_graph_row_d Z ω C S K₀ κ) :
    M.mem κ Q := by
  obtain_dep ⟨a, i, n, s, t, p, ha, hi, hn, _, low, ht, hp, hpk⟩ := row
  have tupleQ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n Q := by
    refine ⟨low.1, low.2.1, ?_⟩
    intro k hk
    obtain_dep ⟨α, hα, hkα⟩ := low.2.2 k hk
    exact ⟨α, belowQ α hα, hkα⟩
  have labelT : M.mem t T := labels t ((skolem.labels t).mpr ⟨a, ha, i, hi, ht⟩)
  exact closedQ κ ⟨n, s, t, p, hn, tupleQ, labelT, hp, rows p κ hpk⟩

/-- 原 Skolem 选择在存在唯一源内见证时产生以该见证为输出的行。 -/
theoremₛ js_collapsing_low_jensen_witness_to_graph_row_l
    {ω c X u C S T D K κ : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C S T D K)
    (witness : Js_collapsing_low_jensen_witness_d Z ω c X u C κ) :
    Js_collapsing_low_graph_row_d Z ω C S K κ := by
  obtain_dep ⟨a, i, n, s, ha, hi, hn, low, tupleSource, hκ, hWitness, unique⟩ := witness
  obtain_dep ⟨t, ht⟩ := (kp_pair_l (ZF.modelsKP Z)).total a i
  obtain_dep ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s
  have htT : M.mem t T := (skolem.labels t).mpr ⟨a, ha, i, hi, ht⟩
  have hsS : M.mem s S := (skolem.params s).mpr ⟨n, hn, tupleSource⟩
  have hpD : M.mem p D := (skolem.domain p).mpr ⟨t, htT, s, hsS, hp⟩
  obtain_dep ⟨x, hxX, hpx⟩ := skolem.graph.2.2 p hpD
  have hxWitness : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x := by
    rcases skolem.value_l (kp_pair_l (ZF.modelsKP Z)) ht hp hpx with real | ⟨absent, _⟩
    · exact real
    · exact (absent ⟨κ, hκ, hWitness⟩).elim
  have hxκ : x = κ := unique x hxX hxWitness
  exact ⟨a, i, n, s, t, p, ha, hi, hn, hsS, low, ht, hp, hxκ ▸ hpx⟩

end LowRows

section Collapsing

variable (V : M.Models ZFC)

/-- 初始截口的低阶缺口证书：或者 `τ ⊆ Q`，或者首个遗漏点处不存在
    低阶 Jensen 见证，甚至连更弱的低阶原图行也不存在。 -/
theoremₛ js_local_core_collapsing_actual_initial_cut_low_gap_l
    {ω Ω τ μ X allowed T D K base c R p C S T₀ D₀ K₀ J : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ μ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ U Q Γ H B F j e R',
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧ M.MemberSubset Γ base ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧ (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j ∧ Ra_height_d Ω B ∧
      (∀ B' F', M.TransitiveSet B' → Mc_iso_d Q B' F' → (B = B' ∧ F = F')) ∧
      H = Q ∧
      ((∀ α, M.mem α τ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∨
        ∃ κ η image,
          M.mem κ τ ∧ M.mem κ η ∧
          Js_internal_cofinality_d X η μ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ η ∧
          (τ = η ∨ M.mem τ η) ∧ ¬ M.mem κ Q ∧
          (∀ α, M.mem α κ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∧
          Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B j κ image ∧ M.mem κ image ∧
          (∀ s t, Rd_entry_d s t j → ∀ i y, M.mem i κ → M.mem y κ →
            (Rd_entry_d i y t ↔ Rd_entry_d i y s)) ∧
          ¬ Js_collapsing_low_graph_row_d (ZFC.models_zf_l V) ω C S K₀ κ ∧
          ¬ Js_collapsing_low_jensen_witness_d (ZFC.models_zf_l V) ω c X p C κ) := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase,
    hull, trace, trB, collapse, reverse, target, map, heightB, unique, HQ, cut⟩ :=
    js_local_core_collapsing_actual_initial_cut_l V hω regularΩ regularτ ωΩ τΩ height
      top baseThick src largest ambient model graph skolem labels rows
  obtain_dep ⟨Q₀, definition₀, closedQ₀⟩ :=
    js_thick_def_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) (ω := ω) (T := T) (U := U) graph
  have same : Q₀ = Q := V.1.eq_of_same_members Q₀ Q
    (fun x => (definition₀ x).trans (definition x).symm)
  subst Q₀
  refine ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull,
    trace, trB, collapse, reverse, target, map, heightB, unique, HQ, ?_⟩
  rcases cut with all | ⟨κ, η, image, hκτ, hκη, inside, ambientη, τη, hκQ,
    below, crit, hκimage, readback⟩
  · exact Or.inl all
  · right
    have noRow : ¬ Js_collapsing_low_graph_row_d (ZFC.models_zf_l V) ω C S K₀ κ := by
      intro row
      exact hκQ (js_collapsing_low_graph_row_mem_l (ZFC.models_zf_l V) skolem labels rows closedQ₀
        (fun α hα => (below α hα).1) row)
    have noWitness : ¬ Js_collapsing_low_jensen_witness_d (ZFC.models_zf_l V) ω c X p C κ := by
      intro witness
      exact noRow (js_collapsing_low_jensen_witness_to_graph_row_l (ZFC.models_zf_l V) skolem witness)
    exact ⟨κ, η, image, hκτ, hκη, inside, ambientη, τη, hκQ, below, crit,
      hκimage, readback, noRow, noWitness⟩

end Collapsing

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
