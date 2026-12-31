import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseThickContinuity
import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreThickInternalCofinalSequence
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.SetTheory.Card.Cofinality.SubsetSequence
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison


/-!
# 厚点原像的内部序数共尾列

本模块把第 110 轮的 `ω` 特例推广到最短内部共尾定义域 `η`。背景共尾度
`τ` 只用于选择需要闭合的点；`η` 由 `Js_internal_cofinality_d` 的实际最短图
给出。相对 `B` 的 ZF 宇宙生产 `η` 长严格共尾列，再沿同一 `Smap` 搬运其图。
本稿不把背景共尾度 `τ` 与内部共尾长度 `η` 等同。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}}

section InternalOrdinalSequence

variable (V : M.Models ZFC)

/-- 最短内部共尾定义域在相对 ZF 宇宙中给出精确共尾度；不涉及背景共尾度。 -/
theoremₛ js_thick_internal_cf_of_graph_l
    {η δ B : M.Domain}
    (trB : M.TransitiveSet B) (nB : Nonempty {value // M.mem value B})
    (pairB : ∀ a b, M.mem a B → M.mem b B →
      ∃ p, M.mem p B ∧ Pair_d M p a b)
    (nativeB : (rt_model_l B nB).Models ZF)
    (hηB : M.mem η B) (hδB : M.mem δ B)
    (inside : Js_internal_cofinality_d B η δ) :
    (rt_model_l B nB).IsCofinality (rt_pair_l trB nB (ZFC.models_zf_l V).1 pairB)
      ⟨η, hηB⟩ ⟨δ, hδB⟩ := by
  let N := rt_model_l B nB
  let J := rt_pair_l trB nB (ZFC.models_zf_l V).1 pairB
  let ηN : N.Domain := ⟨η, hηB⟩
  let δN : N.Domain := ⟨δ, hδB⟩
  have hηOrdN : N.IsOrdinal ηN := rt_ordinal_l trB nB ηN inside.ordinal
  have hηCard : N.IsCardinal J ηN := by
    refine ⟨hηOrdN, ?_⟩
    intro α hα ⟨f, hf⟩
    obtain_dep ⟨graph, graphB, hg⟩ := inside.cofinal
    let gN : N.Domain := ⟨graph, graphB⟩
    have hgFun : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph η δ := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hg.1
    have hgFunN : N.IsSetFunctionFromTo J gN ηN δN :=
      (rt_function_from_l trB nB (ZFC.models_zf_l V).1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l V))) pairB gN ηN δN).mpr hgFun
    obtain_dep ⟨h, hh, hread⟩ := ZF.exists_compositionFunction nativeB J hf.1.1 hgFunN
    have hhBG : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) h.val α.val δ :=
      (rt_function_from_l trB nB (ZFC.models_zf_l V).1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l V))) pairB h α δN).mp hh
    have hcofinal : Js_cofinal_map_d h.val α.val δ := by
      refine ⟨fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hhBG, ?_⟩
      intro b hb
      obtain_dep ⟨i, hi, y, hy, hiy, hby⟩ := hg.2 b hb
      have hiB : M.mem i B := trB η hηB i hi
      have hyB : M.mem y B := trB δ hδB y hy
      let iN : N.Domain := ⟨i, hiB⟩
      let yN : N.Domain := ⟨y, hyB⟩
      have hiyN : N.PairMember J iN yN gN :=
        (rt_entry_l trB nB (ZFC.models_zf_l V).1 ..).mpr hiy
      obtain_dep ⟨a, ha, hai⟩ := hf.2 iN hi
      refine ⟨a.val, ha, y, hy, ?_, hby⟩
      exact (rt_entry_l trB nB (ZFC.models_zf_l V).1 ..).mp
        ((hread a yN).mpr ⟨ha, iN, hai, hiyN⟩)
    exact inside.least α.val h.val hα h.property hcofinal
  have limitN : N.IsLimitOrdinal δN :=
    (rt_limit_l trB nB (ZF.modelsKP (ZFC.models_zf_l V)) δN).mpr inside.limit
  obtain_dep ⟨κ, hκ⟩ := ZF.cofinality_exists_l J nativeB limitN
  obtain_dep ⟨graph, graphB, hg⟩ := inside.cofinal
  let gN : N.Domain := ⟨graph, graphB⟩
  have hgFun : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph η δ := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hg.1
  have hgFunN : N.IsSetFunctionFromTo J gN ηN δN :=
    (rt_function_from_l trB nB (ZFC.models_zf_l V).1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l V))) pairB gN ηN δN).mpr hgFun
  obtain_dep ⟨R, hR⟩ := ZF.exists_range_of_setFunction nativeB J hgFunN.1 hgFunN.2.1
  have hRcof : N.IsCofinalSubset R δN := by
    refine ⟨limitN, fun y hy => ?_, ?_⟩
    · obtain_dep ⟨i, hiy⟩ := (hR y).mp hy
      exact hgFunN.output_mem_of_pairMember hiy
    · intro b
      constructor
      · intro hb
        obtain_dep ⟨i, hi, y, hy, hiy, hby⟩ := hg.2 b.val hb
        have hiB : M.mem i B := trB η hηB i hi
        have hyB : M.mem y B := trB δ hδB y hy
        refine ⟨⟨y, hyB⟩, (hR ⟨y, hyB⟩).mpr ⟨⟨i, hiB⟩, ?_⟩, hby⟩
        exact (rt_entry_l trB nB (ZFC.models_zf_l V).1 ..).mpr hiy
      · rintro ⟨y, hyR, hby⟩
        obtain_dep ⟨i, hiy⟩ := (hR y).mp hyR
        exact limitN.1.transitive y (hgFunN.output_mem_of_pairMember hiy) b hby
  have hle : κ = ηN ∨ N.mem κ ηN :=
    hκ.eq_or_mem_of_cofinalFunctionRange nativeB J hηCard hgFunN hR hRcof
  rcases hle with hEq | hκη
  · exact Eq.ndrec (motive := fun d => N.IsCofinality J d δN) hκ hEq
  · obtain_dep ⟨s, seq⟩ := hκ.hasCofinalSequence
    have seqBG : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s.val κ.val δ :=
      rt_cofinal_up_l trB nB (ZFC.models_zf_l V).1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l V))) pairB (ZF.modelsKP (ZFC.models_zf_l V)) s κ δN seq
    have seqMap : Js_cofinal_map_d s.val κ.val δ := by
      refine ⟨fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) seqBG.isSetFunctionFromTo, ?_⟩
      intro b hb
      obtain_dep ⟨range, rangeSpec, union⟩ := seqBG.isLimit.2.2
      obtain_dep ⟨y, hyRange, hby⟩ := (union b).mp hb
      obtain_dep ⟨i, hiy⟩ := (rangeSpec y).mp hyRange
      exact ⟨i, seqBG.isSetFunctionFromTo.input_mem_of_pairMember hiy,
        y, seqBG.isSetFunctionFromTo.output_mem_of_pairMember hiy, hiy, hby⟩
    exact (inside.least κ.val s.val hκη s.property seqMap).elim

/-- 真实内部共尾图与原像厚点的有界交集生成同一个 `B` 内的 `η` 共尾列。 -/
theoremₛ js_thick_internal_ordinal_sequence_of_graph_l
    {η δ B ΓB : M.Domain}
    (trB : M.TransitiveSet B) (nB : Nonempty {value // M.mem value B})
    (pairB : ∀ a b, M.mem a B → M.mem b B →
      ∃ p, M.mem p B ∧ Pair_d M p a b)
    (nativeB : (rt_model_l B nB).Models ZF)
    (hηB : M.mem η B) (hδB : M.mem δ B) (hΓB : M.mem ΓB B)
    (inside : Js_internal_cofinality_d B η δ)
    (acc : Oc_acc_d ΓB δ) :
    ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s η δ ∧
      ∀ i x, M.mem i η → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB := by
  let N := rt_model_l B nB
  let J := rt_pair_l trB nB (ZFC.models_zf_l V).1 pairB
  let ηN : N.Domain := ⟨η, hηB⟩
  let δN : N.Domain := ⟨δ, hδB⟩
  obtain_dep ⟨A, hAB, hA⟩ :=
    js_thick_internal_bounded_definition_l trB nB nativeB hδB hΓB
  let AN : N.Domain := ⟨A, hAB⟩
  have internalCf : N.IsCofinality J ηN δN :=
    js_thick_internal_cf_of_graph_l V trB nB pairB nativeB hηB hδB inside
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
  have seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s.val η δ :=
    rt_cofinal_up_l trB nB (ZFC.models_zf_l V).1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l V))) pairB (ZF.modelsKP (ZFC.models_zf_l V)) s ηN δN hs
  refine ⟨s.val, s.property, seq, ?_⟩
  intro i x hi hix
  have hiB : M.mem i B := trB η hηB i hi
  have hxB : M.mem x B := (rd_entry_transitive_l trB s.property hix).2
  have hixN : N.PairMember J ⟨i, hiB⟩ ⟨x, hxB⟩ s :=
    (rt_entry_l trB nB (ZFC.models_zf_l V).1 ..).mpr hix
  exact ((hA x).mp (values ⟨i, hiB⟩ ⟨x, hxB⟩ hixN)).2

/-- 背景共尾度 `τ` 只选择内部图；供应者返回实际最短长度 `η`，不声称 `η = τ`。 -/
theoremₛ js_thick_internal_ordinal_supplier_l
    {τ Ω B ΓB : M.Domain}
    (heightB : Ra_height_d Ω B)
    (trB : M.TransitiveSet B) (nB : Nonempty {value // M.mem value B})
    (pairB : ∀ a b, M.mem a B → M.mem b B →
      ∃ p, M.mem p B ∧ Pair_d M p a b)
    (nativeB : (rt_model_l B nB).Models ZF) (hΓB : M.mem ΓB B)
    (internalGraphs : ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ δ →
      Oc_acc_d ΓB δ → ∃ η, M.mem η B ∧ Js_internal_cofinality_d B η δ) :
    ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ δ →
      Oc_acc_d ΓB δ →
      ∃ η s, M.mem η B ∧ Js_internal_cofinality_d B η δ ∧ M.mem s B ∧
        M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s η δ ∧
        ∀ i x, M.mem i η → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB := by
  intro δ δΩ ambient acc
  obtain_dep ⟨η, hηB, inside⟩ := internalGraphs δ δΩ ambient acc
  obtain_dep ⟨s, sB, seq, values⟩ :=
    js_thick_internal_ordinal_sequence_of_graph_l V trB nB pairB nativeB
      hηB ((heightB δ).mp δΩ).1 hΓB inside acc
  exact ⟨η, s, hηB, inside, sB, seq, values⟩

/-- 将 `η` 长序列送入已有图搬运消费者，只得到像点的累积性，不伪造 `cf(Δ) = τ`。 -/
theoremₛ js_thick_internal_ordinal_sequence_collapsing_acc_l
    {ω c e X R B R' j η δ Δ Γ ΓB s : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ) (ΓBB : M.MemberSubset ΓB B)
    (sB : M.mem s B) (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s η δ)
    (values : ∀ i x, M.mem i η → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB)
    (δj : Rd_entry_d δ Δ j) (ηj : Rd_entry_d η η j)
    (fixedLength : ∀ i, M.mem i η → Rd_entry_d i i j) :
    Oc_acc_d Γ Δ := by
  obtain_dep ⟨t, _htX, st⟩ := map.1.1.2.2 s sB
  have sourceCofinal : Js_cofinal_map_d s η δ := by
    refine ⟨fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) seq.isSetFunctionFromTo, ?_⟩
    intro b hb
    obtain_dep ⟨range, rangeSpec, union⟩ := seq.isLimit.2.2
    obtain_dep ⟨y, hyRange, hby⟩ := (union b).mp hb
    obtain_dep ⟨i, hiy⟩ := (rangeSpec y).mp hyRange
    exact ⟨i, seq.isSetFunctionFromTo.input_mem_of_pairMember hiy,
      y, seq.isSetFunctionFromTo.output_mem_of_pairMember hiy, hiy, hby⟩
  have targetCofinal : Js_cofinal_map_d t η Δ :=
    (js_cofinal_graph_image_l (ZFC.models_zf_l V) hω trB trX target model map st ηj δj).mp sourceCofinal
  have entryImage : ∀ i y, M.mem i η → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y t →
      ∃ x, M.mem x δ ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s ∧ Rd_entry_d x y j := by
    intro i y hi hiy
    have hiB : M.mem i B :=
      trB η (map.1.1.input_mem_of_pairMember ηj) i hi
    obtain_dep ⟨x, hxδ, hix⟩ := seq.isSetFunctionFromTo.2.2 i hi
    have hxB : M.mem x B := ΓBB x (values i x hi hix)
    obtain_dep ⟨y', _hy'X, hxy'⟩ := map.1.1.2.2 x hxB
    have hiy' : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y' t :=
      (Smap_d.entry_l (ZFC.models_zf_l V) hω trB trX target model map
        (fixedLength i hi) hxy' st).mp hix
    have same : y = y' :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) targetCofinal.1).1.2 i y y' hiy hiy'
    subst y'
    exact ⟨x, hxδ, hix, hxy'⟩
  have targetValues : ∀ i y, M.mem i η → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y t → M.mem y Γ := by
    intro i y hi hiy
    obtain_dep ⟨x, _hxδ, hix, hxy⟩ := entryImage i y hi hiy
    exact (image y).mpr ⟨x, values i x hi hix, hxy⟩
  have limitΔ : M.IsLimitOrdinal Δ :=
    (map.limit_l (ZFC.models_zf_l V) hω trB trX target model δj).mp seq.isLimitOrdinal
  refine ⟨?_, ?_⟩
  · obtain_dep ⟨b, hbΔ⟩ := limitΔ.2.1
    obtain_dep ⟨i, hi, y, hyΔ, hiy, _hby⟩ := targetCofinal.2 b hbΔ
    exact ⟨y, hyΔ, targetValues i y hi hiy⟩
  · intro b hb
    obtain_dep ⟨i, hi, y, hyΔ, hiy, hby⟩ := targetCofinal.2 b hb
    exact ⟨y, hyΔ, hby, targetValues i y hi hiy⟩

/-- 现有序列消费者的直接接线；`ambientη` 是独立背景前提，不是由内部共尾度推出的。 -/
theoremₛ js_thick_internal_ordinal_sequence_existing_consumer_l
    {ω c e X R B R' j η δ Δ Γ ΓB s : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ) (ΓBB : M.MemberSubset ΓB B)
    (sB : M.mem s B) (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s η δ)
    (values : ∀ i x, M.mem i η → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB)
    (δj : Rd_entry_d δ Δ j) (ηj : Rd_entry_d η η j)
    (fixedLength : ∀ i, M.mem i η → Rd_entry_d i i j)
    (ambientη : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) η δ) :
    Oc_acc_d Γ Δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) η Δ := by
  exact js_collapsing_cofinal_sequence_image_acc_l V hω trB trX target model map
    image ΓBB sB seq values δj ηj fixedLength ambientη

/-- 从内部图供应者到像点累积性的端到端消费者；背景 `τ` 与内部 `η` 始终分离。 -/
theoremₛ js_thick_internal_ordinal_supplier_collapsing_acc_l
    {ω Ω τ c e X R B R' j Γ ΓB : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (heightB : Ra_height_d Ω B)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j)
    (nB : Nonempty {value // M.mem value B})
    (pairB : ∀ a b, M.mem a B → M.mem b B →
      ∃ p, M.mem p B ∧ Pair_d M p a b)
    (nativeB : (rt_model_l B nB).Models ZF) (hΓB : M.mem ΓB B)
    (internalGraphs : ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ δ →
      Oc_acc_d ΓB δ → ∃ η, M.mem η B ∧ Js_internal_cofinality_d B η δ)
    (lengthFixed : ∀ δ η, M.mem δ Ω → M.mem η B →
      Js_internal_cofinality_d B η δ →
      Rd_entry_d η η j ∧ ∀ i, M.mem i η → Rd_entry_d i i j) :
    ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ δ →
      Oc_acc_d ΓB δ →
      ∃ η Δ, Js_internal_cofinality_d B η δ ∧ Rd_entry_d δ Δ j ∧ Oc_acc_d Γ Δ := by
  have ΓBB : M.MemberSubset ΓB B := fun b hb => by
    obtain_dep ⟨_a, _haΓ, hba⟩ := ((read b).mp hb).2
    exact map.1.1.input_mem_of_pairMember hba
  intro δ δΩ ambient acc
  obtain_dep ⟨η, s, hηB, inside, sB, seq, values⟩ :=
    js_thick_internal_ordinal_supplier_l V heightB trB nB pairB nativeB hΓB
      internalGraphs δ δΩ ambient acc
  have δB : M.mem δ B := ((heightB δ).mp δΩ).1
  obtain_dep ⟨Δ, _ΔX, δj⟩ := map.1.1.2.2 δ δB
  obtain_dep ⟨ηj, fixedLength⟩ := lengthFixed δ η δΩ hηB inside
  exact ⟨η, Δ, inside, δj, js_thick_internal_ordinal_sequence_collapsing_acc_l V hω trB trX
    target model map image ΓBB sB seq values δj ηj fixedLength⟩

end InternalOrdinalSequence

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
