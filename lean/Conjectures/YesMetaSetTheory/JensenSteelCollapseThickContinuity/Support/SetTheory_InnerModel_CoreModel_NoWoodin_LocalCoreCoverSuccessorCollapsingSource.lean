import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroMeasuredTargetTuple.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseModelChoice
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability.PhalanxSuccessorStability
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.InternalCardinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedGap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.Source.CollectionBasis
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step


/-! # 从原鼠的后继正确性恢复实际截段的最大内部基数

本模块只证明 Lemma 6.1 证明中调用 Theorem 3.1 之前的独立截段步骤。原鼠的
内部后继正确性先在完整载体中给出每个较低序数到 `μ` 的实际单射。单射图是
`Ω` 有界的，因此截段实际早期代码可用一个有界 `Δ₀` 公式逐元素刻画它。实际
截段理论分离出同一图，再以外延性识别；随后环境基数性经传递隶属解释下传，
组装截段的最大内部基数，并送入原有的 stable-collapse 选择定理。

原编号图的显式早期有界代码是明确的剩余输入；这里没有假定任何逐 `β` 的
编号图已经位于截段，也没有把 Theorem 3.1 本身当作已形式化结论。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u

variable {M : Structure.{u}}

section Preprocessing

variable (Z : M.Models ZF)

/-- 论文 Theorem 3.1 所给真实可迭代鼠的本地输入包。`literal` 保留同一
    隶属节点的实际传递性证据；`source` 是临界点为 `μ` 的编号源。 -/
structure Js_cover_successor_mouse_d
    (ω μ Ω c K X R : M.Domain) : Prop where
  iterable : It_source_d Z ω c
  literal : It_mem_d (kp_pair_l (ZF.modelsKP Z)) c
  model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R
  source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R
  successor : Js_internal_cardinal_successor_d Z X μ Ω

/-- 实际 `Ω` 截段为每张所用原编号图提供的显式早期有界代码。代码由截段中的
    载体 `Q`、截段参数和一个 `Δ₀` 公式组成，并逐元素刻画原图 `f`；它不直接
    断言 `f` 属于截段。 -/
structure Js_cover_early_numbering_codes_d
    (X B c R Ω μ : M.Domain) : Prop where
  code : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R
  subset : M.MemberSubset B X
  numbering_code : ∀ {β f : M.Domain},
    M.mem β Ω → M.mem f X → Ra_bounded_d Ω f → Sc_index_d μ β f →
    ∃ (n : Nat) (φ : UnarySchema n) (ρ : Env M n) (Q : M.Domain),
      Formula.IsDelta0 φ.code.erase ∧ M.mem Q B ∧
      (∀ i, M.mem (ρ.bound i) B) ∧
      ∀ p, M.mem p f ↔ M.mem p Q ∧ φ.denote ρ p

/-- 原鼠中指向 `μ` 的单射图由显式早期代码逐元素刻画；实际截段理论分离出
    同一图，再以外延性识别。返回的是同一张图，而非另一个逐点指定的编号。 -/
private theoremₛ js_cover_recover_bounded_successor_index_l
    {ω μ Ω K X B c R' β f : M.Domain}
    (oμ : M.IsOrdinal μ) (oΩ : M.IsOrdinal Ω) (μΩ : M.mem μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K B R')
    (early : Js_cover_early_numbering_codes_d Z X B c R' Ω μ)
    (βΩ : M.mem β Ω) (fX : M.mem f X)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ) :
    ∃ g, M.mem g B ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g β μ := by
  have bounded : Ra_bounded_d Ω f := by
    refine Or.inr ?_
    intro p hp
    have fn := fn0_of_function_l (ZF.modelsKP Z) inj.1
    obtain_dep ⟨a, aβ, b, bμ, tag⟩ := fn.1 p hp
    exact ⟨a, oΩ.transitive β βΩ a aβ, b, oΩ.transitive μ μΩ b bμ, tag⟩
  have index : Sc_index_d μ β f := Sc_index_d.of_injection_l (ZF.modelsKP Z) oμ inj
  obtain_dep ⟨n, φ, ρ, Q, hΔ, hQB, hρ, hchar⟩ :=
    early.numbering_code βΩ fX bounded index
  obtain_dep ⟨g, gB, spec⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z segment.omega segment.transitive early.code segment.theory
      φ hΔ ρ hρ hQB
  have same : ∀ p, M.mem p g ↔ M.mem p f := by
    intro p
    exact (spec p).trans (hchar p).symm
  have eq : g = f := Z.1.eq_of_same_members g f same
  exact ⟨f, eq ▸ gB, inj⟩

/-- 环境基数性向实际截段的传递隶属模型下传；后继正确性提供的所有较低序数
    编号图再经显式早期代码分离恢复，故同一个 `μ` 是截段的最大内部基数。 -/
theoremₛ js_cover_truncation_largest_cardinal_l
    {ω μ Ω c K K' X B R R' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (height : Ra_height_d Ω B)
    (early : Js_cover_early_numbering_codes_d Z X B c R' Ω μ)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) μ) :
    Js_internal_cardinal_d Z segment μ ∧ Js_phalanx_largest_cardinal_d Z B μ := by
  have numbering := js_phalanx_internal_successor_numbering_l Z source next
  have oΩ : M.IsOrdinal Ω := numbering.1
  have μΩ : M.mem μ Ω := numbering.2.1
  have oμ : M.IsOrdinal μ := cardμ.1
  have μB : M.mem μ B := ((height μ).mp μΩ).1
  let nonempty : Nonempty {x // M.mem x B} := ⟨⟨ω, segment.omega_mem⟩⟩
  let pairs := (segment.algebra_l (ZF.modelsKP Z)).pair
  let relative := rt_model_l B nonempty
  let pairing := rt_pair_l segment.transitive nonempty Z.1 pairs
  have internalCard : relative.IsCardinal pairing ⟨μ, μB⟩ :=
    rt_cardinal_l segment.transitive nonempty Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs ⟨μ, μB⟩ cardμ
  have internal : Js_internal_cardinal_d Z segment μ := ⟨μB, internalCard⟩
  refine ⟨internal, oμ, μB, ?_, ?_⟩
  · intro a f aμ fB bij
    have aB : M.mem a B := segment.transitive μ μB a aμ
    let aa : relative.Domain := ⟨a, aB⟩
    let ff : relative.Domain := ⟨f, fB⟩
    have internalBij : relative.IsSetBijectionFromTo pairing ff aa ⟨μ, μB⟩ :=
      (rt_bijection_l segment.transitive nonempty Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs
        ff aa ⟨μ, μB⟩).mpr bij
    exact internalCard.2 aa aμ ⟨ff, internalBij⟩
  · intro a aB oa
    have aΩ : M.mem a Ω := (height a).mpr ⟨aB, oa⟩
    obtain_dep ⟨f, fX, inj⟩ := numbering.2.2.2.2 a aΩ
    obtain_dep ⟨g, gB, injg⟩ :=
      js_cover_recover_bounded_successor_index_l Z oμ oΩ μΩ segment early aΩ fX inj
    exact ⟨g, gB, Sc_index_d.of_injection_l (ZF.modelsKP Z) oμ injg⟩

/-- 将真实可迭代鼠输入包接入上述截段转移；可迭代性与字面隶属证据随输入保留，
    本定理只使用其中的实际编号源和后继正确性。 -/
theoremₛ js_cover_successor_mouse_truncation_largest_cardinal_l
    {ω μ Ω c c' K K' X B R R' : M.Domain}
    (mouse : Js_cover_successor_mouse_d Z ω μ Ω c K X R)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (height : Ra_height_d Ω B)
    (early : Js_cover_early_numbering_codes_d Z X B c' R' Ω μ)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) μ) :
    Js_internal_cardinal_d Z segment μ ∧ Js_phalanx_largest_cardinal_d Z B μ := by
  exact js_cover_truncation_largest_cardinal_l Z mouse.source mouse.successor
    segment height early cardμ

end Preprocessing

section Collapse

variable (V : M.Models ZFC)

/-- 把实际截段的最大内部基数接入原有 stable-collapse 选择定理。目标载体的
    最大基数、目标内共尾数和目标稳定性均不是新增输入。 -/
theoremₛ js_cover_successor_stable_collapse_candidate_l
    {ω Ω τ μ cM c alphabet alphabet' X Y R R' J
      allowed T D K base p C S T₀ D₀ K₀ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (mouse : Js_cover_successor_mouse_d (ZFC.models_zf_l V) ω μ Ω cM alphabet X R)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω μ alphabet' Y R')
    (height : Ra_height_d Ω Y)
    (early : Js_cover_early_numbering_codes_d (ZFC.models_zf_l V) X Y c R' Ω μ)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) μ)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y Ω τ allowed Y) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω J Y R')
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ μ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c Y R') (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D Y)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c Y p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    Js_internal_cardinal_d (ZFC.models_zf_l V) segment μ ∧
      ∃ U Q B F j e Rout,
        (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Y Ω τ allowed A) ∧
        (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Y T K U x) ∧
        M.TransitiveSet B ∧ Mc_iso_d Q B F ∧
        (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
        Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B Rout ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B Y j ∧ Ra_height_d Ω B ∧
        Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) B μ ∧ Rd_entry_d μ μ j ∧ M.mem τ B ∧
        ((∀ α, M.mem α τ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∨
          ∃ κ η image,
            M.mem κ τ ∧ M.mem κ η ∧
            Js_internal_cofinality_d Y η μ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ η ∧
            (τ = η ∨ M.mem τ η) ∧ ¬ M.mem κ Q ∧
            (∀ α, M.mem α κ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∧
            Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B j κ image ∧ M.mem κ image ∧
            ∀ s t, Rd_entry_d s t j → ∀ i y, M.mem i κ → M.mem y κ →
              (Rd_entry_d i y t ↔ Rd_entry_d i y s)) := by
  obtain_dep ⟨internal, largest⟩ :=
    js_cover_successor_mouse_truncation_largest_cardinal_l (ZFC.models_zf_l V) mouse segment height early cardμ
  refine ⟨internal, ?_⟩
  exact js_local_core_stable_collapse_candidate_l V hω regularΩ regularτ ωΩ τΩ
    height top baseThick src largest cardμ ambient model graph skolem labels rows

end Collapse

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
