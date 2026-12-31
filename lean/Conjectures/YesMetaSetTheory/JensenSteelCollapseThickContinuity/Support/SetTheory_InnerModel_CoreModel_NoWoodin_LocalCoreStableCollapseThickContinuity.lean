import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseThickPullback
import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseInternalCofinality
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxSuccessorCofinality
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection.CollapsingIterationCofinality
import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickFilter
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.FunctionImage
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace


/-! # 定值厚壳原像的连续性条件

第 108 轮给出真实原像 `ΓB`、无界性及 `j ‘’ ΓB = Γ`。本稿只补闭合性
所需的生产条件：`B` 内编码的共尾序列表经同一 `Smap` 实际图搬运后，在
`j(δ)` 中共尾，并保持相同的背景共尾度。由此可用原 `Γ` 的闭性证明
`ΓB` 的 `τ` 点闭合性。

严格短于 `τ` 的共尾序列另有共尾度问题：若其长度 `λ < τ`，则
`cf(δ) ≤ λ < τ`，原强厚集在 `cf(δ) = τ` 点的闭性不能直接使用。
本稿把这种情形写成显式的 `closedAt` 条件，不把它伪装成完整厚性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}}

section Continuity

variable (V : M.Models ZFC)

/-- 原像的 allowed 限制由精确像公式和 allowed 沿逆图的封闭性读回，
    不需要 `B` 的厚性。 -/
theoremₛ js_thick_collapsing_pullback_allowed_l
    {Ω τ j allowed Γ ΓB : M.Domain}
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (allowedPullback : ∀ b a, Rd_entry_d b a j → M.mem a allowed → M.mem b allowed)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j) :
    M.MemberSubset ΓB allowed := by
  intro b hb
  obtain_dep ⟨a, haΓ, hba⟩ := ((read b).mp hb).2
  exact allowedPullback b a hba (strong.2 a haΓ)

/-- `B` 内编码的共尾序列表经实际 `Smap` 图搬运后，在 `j(δ)` 中共尾。
    同时证明 `j(δ)` 的背景共尾度仍为原长度。 -/
theoremₛ js_collapsing_cofinal_sequence_image_acc_l
    {ω c e X R B R' j len δ Δ Γ ΓB s : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ) (ΓBB : M.MemberSubset ΓB B)
    (sB : M.mem s B) (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s len δ)
    (values : ∀ i x, M.mem i len → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB)
    (δj : Rd_entry_d δ Δ j) (lenj : Rd_entry_d len len j)
    (fixedLength : ∀ i, M.mem i len → Rd_entry_d i i j)
    (cfδ : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) len δ) :
    Oc_acc_d Γ Δ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) len Δ := by
  let Kp := ZF.modelsKP (ZFC.models_zf_l V)
  obtain_dep ⟨t, _htX, st⟩ := map.1.1.2.2 s sB
  have sourceCofinal : Js_cofinal_map_d s len δ := by
    refine ⟨fn0_of_function_l Kp seq.isSetFunctionFromTo, ?_⟩
    intro b hb
    obtain_dep ⟨range, rangeSpec, union⟩ := seq.isLimit.2.2
    obtain_dep ⟨y, hyRange, hby⟩ := (union b).mp hb
    obtain_dep ⟨i, hiy⟩ := (rangeSpec y).mp hyRange
    exact ⟨i, seq.isSetFunctionFromTo.input_mem_of_pairMember hiy,
      y, seq.isSetFunctionFromTo.output_mem_of_pairMember hiy, hiy, hby⟩
  have targetCofinal : Js_cofinal_map_d t len Δ :=
    (js_cofinal_graph_image_l (ZFC.models_zf_l V) hω trB trX target model map st lenj δj).mp sourceCofinal
  have entryImage : ∀ i y, M.mem i len → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y t →
      ∃ x, M.mem x δ ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s ∧ Rd_entry_d x y j := by
    intro i y hi hiy
    have hiB : M.mem i B :=
      trB len (map.1.1.input_mem_of_pairMember lenj) i hi
    obtain_dep ⟨x, hxδ, hix⟩ := seq.isSetFunctionFromTo.2.2 i hi
    have hxB : M.mem x B := ΓBB x (values i x hi hix)
    obtain_dep ⟨y', _hy'X, hxy'⟩ := map.1.1.2.2 x hxB
    have hiy' : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y' t :=
      (Smap_d.entry_l (ZFC.models_zf_l V) hω trB trX target model map
        (fixedLength i hi) hxy' st).mp hix
    have same : y = y' :=
      (fn0_function_l Kp targetCofinal.1).1.2 i y y' hiy hiy'
    subst y'
    exact ⟨x, hxδ, hix, hxy'⟩
  have targetValues : ∀ i y, M.mem i len → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i y t → M.mem y Γ := by
    intro i y hi hiy
    obtain_dep ⟨x, _hxδ, hix, hxy⟩ := entryImage i y hi hiy
    exact (image y).mpr ⟨x, values i x hi hix, hxy⟩
  have continuous : ∀ y, M.mem y Δ →
      ∃ x z, M.mem x δ ∧ Rd_entry_d x z j ∧ M.mem y z := by
    intro y hy
    obtain_dep ⟨i, hi, z, _hzΔ, hiz, hyz⟩ := targetCofinal.2 y hy
    obtain_dep ⟨x, hxδ, _hix, hxz⟩ := entryImage i z hi hiz
    exact ⟨x, z, hxδ, hxz, hyz⟩
  have cfΔ : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) len Δ :=
    (js_collapsing_iteration_ambient_cofinality_l (ZFC.models_zf_l V) hω trB trX target model map
      δj cfδ seq continuous).1
  have limitΔ : M.IsLimitOrdinal Δ :=
    (map.limit_l (ZFC.models_zf_l V) hω trB trX target model δj).mp seq.isLimitOrdinal
  refine ⟨?_, cfΔ⟩
  constructor
  · obtain_dep ⟨b, hbΔ⟩ := limitΔ.2.1
    obtain_dep ⟨i, hi, y, hyΔ, hiy, _hby⟩ := targetCofinal.2 b hbΔ
    exact ⟨y, hyΔ, targetValues i y hi hiy⟩
  · intro b hb
    obtain_dep ⟨i, hi, y, hyΔ, hiy, hby⟩ := targetCofinal.2 b hb
    exact ⟨y, hyΔ, hby, targetValues i y hi hiy⟩

/-- 原 `Γ` 在一个 `cf = τ` 的像点闭合时，同一原像点属于 `ΓB`。 -/
theoremₛ js_thick_collapsing_pullback_closed_point_l
    {ω Ω τ c e X R B R' j allowed Γ ΓB δ Δ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ) (height : Ra_height_d Ω X)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j)
    (δΩ : M.mem δ Ω) (δj : Rd_entry_d δ Δ j)
    (cfΔ : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ Δ) (acc : Oc_acc_d Γ Δ) :
    M.mem δ ΓB := by
  have oδ : M.IsOrdinal δ := regularΩ.isCardinal.1.mem δΩ
  have oΔ : M.IsOrdinal Δ := map.ordinal_l (ZFC.models_zf_l V) hω trB trX target model δj oδ
  have ΔΩ : M.mem Δ Ω :=
    (height Δ).mpr ⟨map.1.1.output_mem_of_pairMember δj, oΔ⟩
  have ΔΓ : M.mem Δ Γ := strong.1.2.2 Δ ΔΩ cfΔ acc
  exact (read δ).mpr ⟨δΩ, Δ, ΔΓ, δj⟩

/-- 若每个 `τ` 共尾聚点都有 `B` 内编码的共尾序列表，则真实原像是
    `τ`-club。外部 ZFC 中存在的序列不自动满足这里的 `s ∈ B`。 -/
theoremₛ js_thick_collapsing_pullback_tau_club_l
    {ω Ω τ c e X R B R' j allowed Γ ΓB : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (height : Ra_height_d Ω X) (heightB : Ra_height_d Ω B)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j)
    (unbounded : Oc_unbounded_d Ω ΓB)
    (τj : Rd_entry_d τ τ j)
    (fixedLength : ∀ i, M.mem i τ → Rd_entry_d i i j)
    (internalSequences : ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ δ →
      Oc_acc_d ΓB δ → ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s τ δ ∧
        ∀ i x, M.mem i τ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB) :
    Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ ΓB := by
  have ΓBB : M.MemberSubset ΓB B := fun b hb => by
    obtain_dep ⟨_a, _haΓ, hba⟩ := ((read b).mp hb).2
    exact map.1.1.input_mem_of_pairMember hba
  refine ⟨fun b hb => ((read b).mp hb).1, unbounded, ?_⟩
  intro δ δΩ cfδ acc
  obtain_dep ⟨s, sB, seq, values⟩ := internalSequences δ δΩ cfδ acc
  have δB : M.mem δ B := ((heightB δ).mp δΩ).1
  obtain_dep ⟨Δ, _ΔX, δj⟩ := map.1.1.2.2 δ δB
  have ⟨accΓ, cfΔ⟩ := js_collapsing_cofinal_sequence_image_acc_l V hω trB trX
    target model map image ΓBB sB seq values δj τj fixedLength cfδ
  exact js_thick_collapsing_pullback_closed_point_l V hω regularΩ trB trX
    target model map strong height read δΩ δj cfΔ accΓ

/-- 上一条件与 allowed 读回组合成原像的强厚性；这是一条条件式生产结论。 -/
theoremₛ js_thick_collapsing_pullback_strong_thick_l
    {ω Ω τ c e X R B R' j allowed Γ ΓB : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (height : Ra_height_d Ω X) (heightB : Ra_height_d Ω B)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j)
    (unbounded : Oc_unbounded_d Ω ΓB)
    (allowedPullback : ∀ b a, Rd_entry_d b a j → M.mem a allowed → M.mem b allowed)
    (τj : Rd_entry_d τ τ j)
    (fixedLength : ∀ i, M.mem i τ → Rd_entry_d i i j)
    (internalSequences : ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ δ →
      Oc_acc_d ΓB δ → ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s τ δ ∧
        ∀ i x, M.mem i τ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB) :
    Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed ΓB := by
  exact ⟨js_thick_collapsing_pullback_tau_club_l V hω regularΩ trB trX target model map
    strong height heightB image read unbounded τj fixedLength internalSequences,
    js_thick_collapsing_pullback_allowed_l V strong allowedPullback read⟩

/-- 严格短序列的上确界闭合需要较低共尾度处的额外闭性。`len < τ`
    已写入结论范围，但证明只使用实际图搬运与显式 `closedAt`。 -/
theoremₛ js_collapsing_pullback_short_sup_closed_l
    {ω Ω τ len c e X R B R' j Γ ΓB s δ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (height : Ra_height_d Ω X) (heightB : Ra_height_d Ω B)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j)
    (_lenτ : M.mem len τ) (sB : M.mem s B)
    (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s len δ)
    (values : ∀ i x, M.mem i len → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB)
    (δΩ : M.mem δ Ω) (lenj : Rd_entry_d len len j)
    (fixedLength : ∀ i, M.mem i len → Rd_entry_d i i j)
    (cfδ : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) len δ)
    (closedAt : ∀ ε, M.mem ε Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) len ε →
      Oc_acc_d Γ ε → M.mem ε Γ) :
    M.mem δ ΓB := by
  have ΓBB : M.MemberSubset ΓB B := fun b hb => by
    obtain_dep ⟨_a, _haΓ, hba⟩ := ((read b).mp hb).2
    exact map.1.1.input_mem_of_pairMember hba
  have δB : M.mem δ B := ((heightB δ).mp δΩ).1
  obtain_dep ⟨Δ, _ΔX, δj⟩ := map.1.1.2.2 δ δB
  have ⟨acc, cfΔ⟩ := js_collapsing_cofinal_sequence_image_acc_l V hω trB trX
    target model map image ΓBB sB seq values δj lenj fixedLength cfδ
  have oδ : M.IsOrdinal δ := regularΩ.isCardinal.1.mem δΩ
  have oΔ : M.IsOrdinal Δ := map.ordinal_l (ZFC.models_zf_l V) hω trB trX target model δj oδ
  have ΔΩ : M.mem Δ Ω :=
    (height Δ).mpr ⟨map.1.1.output_mem_of_pairMember δj, oΔ⟩
  exact (read δ).mpr ⟨δΩ, Δ, closedAt Δ ΔΩ cfΔ acc, δj⟩

/-- `cf(μ) = ω` 的原像闭合特化。`ω` 及每个自然数由 `Smap` 自动固定；
    不使用 `τ ≥ ω₃`、`2^(<τ) < Ω` 或 `∀ α < Ω, α^ω < Ω`。 -/
theoremₛ js_thick_collapsing_pullback_omega_tau_club_l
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
    (internalCountable : ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω δ →
      Oc_acc_d ΓB δ → ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s ω δ ∧
        ∀ i x, M.mem i ω → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB) :
    Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω ω ΓB := by
  have ωB : M.mem ω B := ((heightB ω).mp ωΩ).1
  have ωj : Rd_entry_d ω ω j := map.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω trB trX target model ωB
  have fixed : ∀ i, M.mem i ω → Rd_entry_d i i j :=
    map.natural_l (ZFC.models_zf_l V) hω trB trX target model ωB
  exact js_thick_collapsing_pullback_tau_club_l V hω regularΩ trB trX target model map
    strong height heightB image read unbounded ωj fixed internalCountable

/-- `cf(μ) = ω` 时的条件式强厚原像，是 omega-club 结论的实际消费者。 -/
theoremₛ js_thick_collapsing_pullback_omega_strong_thick_l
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
    (internalCountable : ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω δ →
      Oc_acc_d ΓB δ → ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s ω δ ∧
        ∀ i x, M.mem i ω → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB) :
    Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω ω allowed ΓB := by
  exact ⟨js_thick_collapsing_pullback_omega_tau_club_l V hω regularΩ ωΩ trB trX
    target model map strong height heightB image read unbounded internalCountable,
    js_thick_collapsing_pullback_allowed_l V strong allowedPullback read⟩

/-- 外部 `cf(μ) = ω` 只给出原源内部最短共尾定义域 `η` 满足
    `cf(η) = ω` 且 `ω ≤ η`。同一坍塌反射其实际共尾图；`η` 不必等于 `ω`。 -/
theoremₛ js_local_core_stable_collapse_countable_cofinality_l
    {ω K W R target c e B R' j : M.Domain}
    (hω : M.IsOmega ω) (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω K W R)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) W target)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω target)
    (trB : M.TransitiveSet B)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c W R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B W j)
    (hTarget : M.mem target B) (fixedTarget : Rd_entry_d target target j) :
    ∃ η domainB graphB graphW,
      Js_internal_cofinality_d W η target ∧
      M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω η ∧ (ω = η ∨ M.mem ω η) ∧
      M.mem domainB B ∧ Js_internal_cofinality_d B domainB target ∧
      Rd_entry_d domainB η j ∧
      M.mem graphB B ∧ M.mem graphW W ∧ Rd_entry_d graphB graphW j ∧
      Js_cofinal_map_d graphB domainB target ∧ Js_cofinal_map_d graphW η target := by
  obtain_dep ⟨η, inside, ambientη, lower, _shortest⟩ :=
    js_local_core_source_largest_cofinality_l (ZFC.models_zf_l V) source largest ambient
  obtain_dep ⟨domainB, graphB, graphW, domainBMem, insideB, domainImage,
    graphBMem, graphWMem, graphImage, graphMapB, graphMapW⟩ :=
    js_local_core_collapse_reflect_internal_cofinality_l V hω trB source.transitive
      targetModel sourceModel map hTarget largest.2.1 fixedTarget inside
  exact ⟨η, domainB, graphB, graphW, inside, ambientη, lower, domainBMem, insideB,
    domainImage, graphBMem, graphWMem, graphImage, graphMapB, graphMapW⟩

end Continuity

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
