import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseThickContinuity
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Card.Cofinality.SubsetSequence
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison


/-!
# 厚点原像的内部可数共尾列

本模块只处理 `τ = ω` 的内部编号场景。背景 `cf(δ) = ω` 用于选择需要
闭合的点；真正用于生产序列的是 `B` 内定义域为 `ω` 的最短共尾图。
`ΓB ∩ δ` 由 `B` 的分离公理实际构造，严格共尾列也由 `B` 内的递归接口
生产，随后沿传递相对模型解码回背景。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}}

section InternalSequence

variable (V : M.Models ZFC)

/-- 在同一个 `B` 内分离出原像厚点低于 `δ` 的实际有界部分。 -/
theoremₛ js_thick_internal_bounded_definition_l
    {B δ ΓB : M.Domain}
    (trB : M.TransitiveSet B) (nB : Nonempty {value // M.mem value B})
    (nativeB : (rt_model_l B nB).Models ZF)
    (hδB : M.mem δ B) (hΓB : M.mem ΓB B) :
    ∃ A, M.mem A B ∧ ∀ x, M.mem x A ↔ M.mem x δ ∧ M.mem x ΓB := by
  let N := rt_model_l B nB
  let δN : N.Domain := ⟨δ, hδB⟩
  let ΓN : N.Domain := ⟨ΓB, hΓB⟩
  let ρ : Env N 1 := ⟨fun _ => ΓN, fun _ => ΓN⟩
  let φ : UnarySchema 1 := { code := closedₛ (.mem .newest (.bound 1)) }
  have read (x : N.Domain) : φ.denote ρ x ↔ N.mem x ΓN := by
    simp only [φ, schema_read, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Term.eval_bound_one_push]
    rfl
  obtain_dep ⟨A, hA⟩ := ZF.separation_exists_d nativeB φ ρ δN
  have hsub : N.MemberSubset A δN := fun x hx => ((hA x).mp hx).1
  refine ⟨A.val, A.property, fun x => ?_⟩
  constructor
  · intro hxA
    have hxδ : M.mem x δ := hsub ⟨x, trB A.val A.property x hxA⟩ hxA
    have hxB : M.mem x B := trB δ hδB x hxδ
    exact ⟨hxδ, (read ⟨x, hxB⟩).mp ((hA ⟨x, hxB⟩).mp hxA).2⟩
  · rintro ⟨hxδ, hxΓ⟩
    have hxB : M.mem x B := trB δ hδB x hxδ
    exact (hA ⟨x, hxB⟩).mpr ⟨hxδ, (read ⟨x, hxB⟩).mpr hxΓ⟩

/-- 定义域为 `ω` 的真实内部共尾图给出 `B` 内的精确共尾度 `ω`。 -/
theoremₛ js_thick_internal_cf_omega_of_graph_l
    {ω δ B : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B)
    (nB : Nonempty {value // M.mem value B})
    (pairB : ∀ a b, M.mem a B → M.mem b B →
      ∃ p, M.mem p B ∧ Pair_d M p a b)
    (nativeB : (rt_model_l B nB).Models ZF)
    (hωB : M.mem ω B) (hδB : M.mem δ B)
    (inside : Js_internal_cofinality_d B ω δ) :
    (rt_model_l B nB).IsCofinality (rt_pair_l trB nB (ZFC.models_zf_l V).1 pairB)
      ⟨ω, hωB⟩ ⟨δ, hδB⟩ := by
  let N := rt_model_l B nB
  let J := rt_pair_l trB nB (ZFC.models_zf_l V).1 pairB
  let ωN : N.Domain := ⟨ω, hωB⟩
  let δN : N.Domain := ⟨δ, hδB⟩
  have hωN : N.IsOmega ωN := rt_omega_l trB nB (ZFC.models_zf_l V).1 ωN hω
  have limitN : N.IsLimitOrdinal δN :=
    (rt_limit_l trB nB (ZF.modelsKP (ZFC.models_zf_l V)) δN).mpr inside.limit
  obtain_dep ⟨κ, hκ⟩ := ZF.cofinality_exists_l J nativeB limitN
  have hωCard : N.IsCardinal J ωN :=
    rt_cardinal_l trB nB (ZFC.models_zf_l V).1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l V))) pairB ωN
      (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω)
  obtain_dep ⟨graph, graphB, hg⟩ := inside.cofinal
  let gN : N.Domain := ⟨graph, graphB⟩
  have hgFn : Fn0_d ω δ graph := hg.1
  have hgFun : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph ω δ := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hgFn
  have hgFunN : N.IsSetFunctionFromTo J gN ωN δN :=
    (rt_function_from_l trB nB (ZFC.models_zf_l V).1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l V))) pairB gN ωN δN).mpr hgFun
  obtain_dep ⟨R, hR⟩ := ZF.exists_range_of_setFunction nativeB J hgFunN.1 hgFunN.2.1
  have hRcof : N.IsCofinalSubset R δN := by
    refine ⟨limitN, fun y hy => ?_, ?_⟩
    · obtain_dep ⟨i, hiy⟩ := (hR y).mp hy
      exact hgFunN.output_mem_of_pairMember hiy
    · intro b
      constructor
      · intro hb
        obtain_dep ⟨i, hi, y, hy, hiy, hby⟩ := hg.2 b.val hb
        have hiB : M.mem i B := trB ω hωB i hi
        have hyB : M.mem y B := trB δ hδB y hy
        refine ⟨⟨y, hyB⟩, (hR ⟨y, hyB⟩).mpr ⟨⟨i, hiB⟩, ?_⟩, hby⟩
        exact (rt_entry_l trB nB (ZFC.models_zf_l V).1 ..).mpr hiy
      · rintro ⟨y, hyR, hby⟩
        obtain_dep ⟨i, hiy⟩ := (hR y).mp hyR
        exact limitN.1.transitive y (hgFunN.output_mem_of_pairMember hiy) b hby
  have hle : κ = ωN ∨ N.mem κ ωN :=
    hκ.eq_or_mem_of_cofinalFunctionRange nativeB J hωCard hgFunN hR hRcof
  obtain_dep ⟨_, seq⟩ := hκ.hasCofinalSequence
  have hκLim : N.IsLimitOrdinal κ := seq.length_isLimitOrdinal nativeB
  have hωsub : N.MemberSubset ωN κ := hωN.subset_limitOrdinal (ZF.modelsKP nativeB) hκLim
  rcases hle with hEq | hκω
  · change N.IsCofinality J ωN δN
    rw [← hEq]
    exact hκ
  · exact (hκLim.1.wellOrder.linear.irrefl κ (hωsub κ hκω) (hωsub κ hκω)).elim

/-- 真实内部共尾图与原像厚点的有界交集生成同一个 `B` 内的 `ω` 共尾列。 -/
theoremₛ js_thick_internal_countable_sequence_of_graph_l
    {ω δ B ΓB : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B)
    (nB : Nonempty {value // M.mem value B})
    (pairB : ∀ a b, M.mem a B → M.mem b B →
      ∃ p, M.mem p B ∧ Pair_d M p a b)
    (nativeB : (rt_model_l B nB).Models ZF)
    (hωB : M.mem ω B) (hδB : M.mem δ B) (hΓB : M.mem ΓB B)
    (inside : Js_internal_cofinality_d B ω δ)
    (acc : Oc_acc_d ΓB δ) :
    ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s ω δ ∧
      ∀ i x, M.mem i ω → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB := by
  let N := rt_model_l B nB
  let J := rt_pair_l trB nB (ZFC.models_zf_l V).1 pairB
  let ωN : N.Domain := ⟨ω, hωB⟩
  let δN : N.Domain := ⟨δ, hδB⟩
  obtain_dep ⟨A, hAB, hA⟩ :=
    js_thick_internal_bounded_definition_l trB nB nativeB hδB hΓB
  let AN : N.Domain := ⟨A, hAB⟩
  have internalCf : N.IsCofinality J ωN δN :=
    js_thick_internal_cf_omega_of_graph_l V hω trB nB pairB nativeB hωB hδB inside
  have limitN : N.IsLimitOrdinal δN :=
    (rt_limit_l trB nB (ZF.modelsKP (ZFC.models_zf_l V)) δN).mpr inside.limit
  have cofN : N.IsCofinalSubset AN δN := by
    refine ⟨limitN, fun x hx => ?_, ?_⟩
    · exact ((hA x.val).mp hx).1
    · intro x
      constructor
      · intro hxδ
        obtain_dep ⟨ξ, hξδ, hxξ, hξΓ⟩ := acc.2 x.val hxδ
        have hξB : M.mem ξ B := trB δ hδB ξ hξδ
        exact ⟨⟨ξ, hξB⟩, (hA ξ).mpr ⟨hξδ, hξΓ⟩, hxξ⟩
      · rintro ⟨y, hyA, hxy⟩
        exact limitN.1.transitive y ((hA y.val).mp hyA).1 x hxy
  obtain_dep ⟨s, hs, values⟩ := ZF.cofinal_subset_sequence_l J nativeB internalCf cofN
  have seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s.val ω δ :=
    rt_cofinal_up_l trB nB (ZFC.models_zf_l V).1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l V))) pairB (ZF.modelsKP (ZFC.models_zf_l V)) s ωN δN hs
  refine ⟨s.val, s.property, seq, ?_⟩
  intro i x hi hix
  have hiB : M.mem i B := trB ω hωB i hi
  have hxB : M.mem x B := (rd_entry_transitive_l trB s.property hix).2
  have hixN : N.PairMember J ⟨i, hiB⟩ ⟨x, hxB⟩ s :=
    (rt_entry_l trB nB (ZFC.models_zf_l V).1 ..).mpr hix
  exact ((hA x).mp (values ⟨i, hiB⟩ ⟨x, hxB⟩ hixN)).2

/-- 第 109 轮 `internalCountable` 的实际供应者；背景共尾度只用于选择内部图。 -/
theoremₛ js_thick_internal_countable_supplier_l
    {ω Ω B ΓB : M.Domain}
    (hω : M.IsOmega ω) (heightB : Ra_height_d Ω B) (ωΩ : M.mem ω Ω)
    (trB : M.TransitiveSet B) (nB : Nonempty {value // M.mem value B})
    (pairB : ∀ a b, M.mem a B → M.mem b B →
      ∃ p, M.mem p B ∧ Pair_d M p a b)
    (nativeB : (rt_model_l B nB).Models ZF) (hΓB : M.mem ΓB B)
    (internalGraphs : ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω δ →
      Oc_acc_d ΓB δ → Js_internal_cofinality_d B ω δ) :
    ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω δ →
      Oc_acc_d ΓB δ → ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s ω δ ∧
        ∀ i x, M.mem i ω → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB := by
  intro δ δΩ ambient acc
  exact js_thick_internal_countable_sequence_of_graph_l V hω trB nB pairB nativeB
    ((heightB ω).mp ωΩ).1 ((heightB δ).mp δΩ).1 hΓB
    (internalGraphs δ δΩ ambient acc) acc

/-- 将上述供应者接入第 109 轮的真实消费者，得到原像的 `ω` 强厚性。 -/
theoremₛ js_thick_collapsing_pullback_omega_strong_thick_internal_l
    {ω Ω c e X R B R' j allowed Γ ΓB : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (ωΩ : M.mem ω Ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω ω allowed Γ)
    (height : Ra_height_d Ω X) (heightB : Ra_height_d Ω B)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j)
    (unbounded : Oc_unbounded_d Ω ΓB)
    (allowedPullback : ∀ b a, Rd_entry_d b a j → M.mem a allowed → M.mem b allowed)
    (nB : Nonempty {value // M.mem value B})
    (pairB : ∀ a b, M.mem a B → M.mem b B →
      ∃ p, M.mem p B ∧ Pair_d M p a b)
    (nativeB : (rt_model_l B nB).Models ZF) (hΓB : M.mem ΓB B)
    (internalGraphs : ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω δ →
      Oc_acc_d ΓB δ → Js_internal_cofinality_d B ω δ) :
    Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω ω allowed ΓB := by
  have internalCountable := js_thick_internal_countable_supplier_l V hω heightB ωΩ
    trB nB pairB nativeB hΓB internalGraphs
  exact js_thick_collapsing_pullback_omega_strong_thick_l V hω regularΩ ωΩ trB trX
    target model map strong height heightB image read unbounded allowedPullback internalCountable

end InternalSequence

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
