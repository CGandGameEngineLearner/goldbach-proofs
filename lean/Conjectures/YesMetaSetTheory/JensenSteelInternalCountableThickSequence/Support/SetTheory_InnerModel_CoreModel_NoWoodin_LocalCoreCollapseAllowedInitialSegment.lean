import Conjectures.YesMetaSetTheory.JensenSteelCollapseInternalCofinality.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseThickPullback
import Conjectures.YesMetaSetTheory.JensenSteelCollapseThickContinuity.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStableCollapseThickContinuity
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackThickness


/-! # 定值坍塌中 allowed 的逆图封闭

本稿把两种不同的 allowed 语义分开。若原 allowed 已是序数初段，则实际
`Smap` 的序数单调性给出沿同一图的逆图封闭，并可送入已有的强厚原像定理。
论文 Definition 4.15(b) 实际使用的是内部共尾数避开真实临界点；该语义不是
序数初段。本稿为它保留精确的共尾度反射条件，不把序数单调性误当作共尾度反射。

这里不证明完整厚性、不证明 `τ ⊆ Def^W`，也不完成 Lemma 4.31 或 Lemma 6.1。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u
variable {M : Structure.{u}}

section AllowedPullback

variable (V : M.Models ZFC)

/-- 初等图把目标端序数反射回源端；这是同一 `Smap` 的实际图公式，不是外部良基假设。 -/
private theoremₛ js_collapsing_ordinal_reflect_l
    {ω c e X R B R' j a b : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (hba : Rd_entry_d b a j) (oa : M.IsOrdinal a) : M.IsOrdinal b := by
  let left : Env M 1 := ⟨fun _ => b, fun _ => b⟩
  let right : Env M 1 := ⟨fun _ => a, fun _ => a⟩
  have ordinalLaw := smap_delta_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω trB trX target model map
    (KP.ord0_m (.newest : Term 1)) (by simp -implicitDefEqProofs)
    (KP.ord0_delta_l _) left right (fun _ => hba)
  exact (KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) left .newest).mp
    (ordinalLaw.mpr ((KP.ord0_sat_l (ZF.modelsKP (ZFC.models_zf_l V)) right .newest).mpr oa))

/-- 序数初段型 allowed 沿实际 `Smap` 的逆图封闭。

`initial` 是唯一的额外语义输入：`allowed = θ`，且 `θ ∈ Ω`。由目标端序数性
反射得到源端序数性，再用原 `Smap` 的序数单调性和 `ordinal_down_l` 得到
`b ∈ θ`。不需要 `B` 的完整厚性。 -/
theoremₛ js_collapsing_allowed_initial_segment_pullback_l
    {ω Ω c e X R B R' j θ allowed : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (θΩ : M.mem θ Ω)
    (initial : ∀ a, M.mem a allowed ↔ M.mem a θ) :
    ∀ b a, Rd_entry_d b a j → M.mem a allowed → M.mem b allowed := by
  intro b a hba ha
  have oθ : M.IsOrdinal θ := regularΩ.isCardinal.1.mem θΩ
  have haθ : M.mem a θ := (initial a).mp ha
  have oa : M.IsOrdinal a := oθ.mem haθ
  have ob : M.IsOrdinal b :=
    js_collapsing_ordinal_reflect_l V hω trB trX target model map hba oa
  have hba' : M.MemberSubset b a :=
    Smap_d.ordinal_le_l (ZFC.models_zf_l V) hω trB trX target model map hba ob
  have hbθ : M.mem b θ :=
    ordinal_down_l (ZF.modelsKP (ZFC.models_zf_l V)) ob oθ hba' haθ
  exact (initial b).mpr hbθ

/-- 序数初段型 allowed 直接送入已有的强厚原像定理。

结论仍显式要求 `τ` 固定、逐点固定以及 `B` 内编码的共尾序列表；这些条件
没有被改写为完整厚性。 -/
theoremₛ js_local_core_collapse_allowed_initial_segment_strong_thick_l
    {ω Ω τ c e X R B R' j θ allowed Γ ΓB : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ)
    (height : Ra_height_d Ω X) (heightB : Ra_height_d Ω B)
    (image : Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j)
    (unbounded : Oc_unbounded_d Ω ΓB)
    (θΩ : M.mem θ Ω)
    (initial : ∀ a, M.mem a allowed ↔ M.mem a θ)
    (τj : Rd_entry_d τ τ j)
    (fixedLength : ∀ i, M.mem i τ → Rd_entry_d i i j)
    (internalSequences : ∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ δ →
      Oc_acc_d ΓB δ → ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s τ δ ∧
        ∀ i x, M.mem i τ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB) :
    Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed ΓB := by
  exact js_thick_collapsing_pullback_strong_thick_l V hω regularΩ trB trX target model map
    strong height heightB image read unbounded
    (js_collapsing_allowed_initial_segment_pullback_l V hω regularΩ trB trX target model map
      θΩ initial)
    τj fixedLength internalSequences

/-- 从已有的真实种子原像生产器到初段型 allowed 强厚原像的实际消费者。

输入与 `js_thick_collapsing_seed_pullback_l` 相同；输出保留实际坍塌、逆图、
`Smap`、精确高度、无界性和精确像公式，并增加 `ΓB` 的强厚性。 -/
theoremₛ js_local_core_collapse_allowed_initial_segment_seed_strong_thick_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ θ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K)
    (θΩ : M.mem θ Ω)
    (initial : ∀ a, M.mem a allowed ↔ M.mem a θ)
    : ∃ Q Γ B F j e R' ΓB,
      Mc_iso_d Q B F ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧
      M.TransitiveSet B ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j ∧ Ra_height_d Ω B ∧
      M.MemberSubset ΓB Ω ∧ M.MemberSubset ΓB B ∧
      Oc_unbounded_d Ω ΓB ∧ Ev_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ΓB Γ ∧
      (∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j) ∧
      (Rd_entry_d τ τ j →
        (∀ i, M.mem i τ → Rd_entry_d i i j) →
        (∀ δ, M.mem δ Ω → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ δ →
          Oc_acc_d ΓB δ → ∃ s, M.mem s B ∧ M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s τ δ ∧
            ∀ i x, M.mem i τ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i x s → M.mem x ΓB) →
        Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed ΓB) := by
  obtain_dep ⟨_, Q, Γ, _, B, F, j, e, R', _, _, strong, _, _, _, trB, collapse, reverse,
    target, map, heightB, ΓB, ΓBΩ, ΓBB, unbounded, image, read⟩ :=
    js_thick_collapsing_seed_pullback_l V hω regularΩ regularτ ωΩ τΩ height top baseThick src
      largest model graph skolem labels rows
  refine ⟨Q, Γ, B, F, j, e, R', ΓB, collapse, strong, trB, reverse, target, map, heightB,
    ΓBΩ, ΓBB, unbounded, image, read, ?_⟩
  intro τj fixedLength internalSequences
  exact js_local_core_collapse_allowed_initial_segment_strong_thick_l V hω regularΩ
    trB src.transitive target model map strong height heightB image read unbounded θΩ initial
    τj fixedLength internalSequences

end AllowedPullback

section ForbiddenCriticalPullback

variable (V : M.Models ZFC)

/-- Reflect the actual target cofinality at an image ordinal. Elementarity
    supplies a source cofinality witness and uniqueness identifies its image. -/
theoremₛ js_collapsing_internal_cofinality_preimage_l
    {ω c e X R B R' j : M.Domain}
    (hω : M.IsOmega ω) (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (nx : Nonempty {x // M.mem x X})
    (pair : ∀ x y, M.mem x X → M.mem y X → ∃ p, M.mem p X ∧ Pair_d M p x y)
    (nxB : Nonempty {x // M.mem x B})
    (pairB : ∀ x y, M.mem x B → M.mem y B → ∃ p, M.mem p B ∧ Pair_d M p x y)
    {b : (rt_model_l B nxB).Domain} {a μ : (rt_model_l X nx).Domain}
    (edge : Rd_entry_d b.val a.val j)
    (inside : (rt_model_l X nx).IsCofinality (rt_pair_l trX nx (ZFC.models_zf_l V).1 pair) μ a) :
    ∃ ν : (rt_model_l B nxB).Domain,
      (rt_model_l B nxB).IsCofinality (rt_pair_l trB nxB (ZFC.models_zf_l V).1 pairB) ν b ∧
      Rd_entry_d ν.val μ.val j := by
  let ψ : Formula 1 2 := Formula.isCofinality kpair_convention_l .newest (.bound 1)
  have closed : ψ.FreeClosed := by
    dsimp [ψ]
    apply Formula.isCofinality_freeClosed <;> rfl
  let ρ : Env (rt_model_l B nxB) 1 := ⟨fun _ => b, fun _ => b⟩
  let η : Env (rt_model_l X nx) 1 := ⟨fun _ => a, fun _ => a⟩
  have move {n} (φ : Formula 1 n) (hc : φ.FreeClosed)
      (left : Env (rt_model_l B nxB) n) (right : Env (rt_model_l X nx) n)
      (edges : ∀ i, Rd_entry_d (left.bound i).val (right.bound i).val j) :
      Formula.satisfies left φ ↔ Formula.satisfies right φ := by
    exact (smem_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) target nxB φ left).trans
      ((smap_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω target.1 model.1 map φ hc
        ⟨left.bound, left.free⟩ ⟨right.bound, right.free⟩ edges).trans
        (smem_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) model nx φ right).symm)
  have readB ν : Formula.satisfies (ρ.push ν) ψ ↔
      (rt_model_l B nxB).IsCofinality (rt_pair_l trB nxB (ZFC.models_zf_l V).1 pairB) ν b :=
    Formula.satisfies_isCofinality_iff _ (rt_model_ext_l (ZFC.models_zf_l V).1 trB nxB) _ _ _
  have readX ξ : Formula.satisfies (η.push ξ) ψ ↔
      (rt_model_l X nx).IsCofinality (rt_pair_l trX nx (ZFC.models_zf_l V).1 pair) ξ a :=
    Formula.satisfies_isCofinality_iff _ (rt_model_ext_l (ZFC.models_zf_l V).1 trX nx) _ _ _
  have existsX : Formula.satisfies η (.existsE ψ) := by
    rw [Formula.satisfies_exists_iff]
    exact ⟨μ, (readX μ).mpr inside⟩
  have existsB := (move (.existsE ψ) closed ρ η (fun _ => edge)).mpr existsX
  rw [Formula.satisfies_exists_iff] at existsB
  obtain_dep ⟨ν, witness⟩ := existsB
  obtain_dep ⟨image, imageMem, imageEdge⟩ := map.1.1.2.2 ν.val ν.property
  let ξ : (rt_model_l X nx).Domain := ⟨image, imageMem⟩
  have forward := (move ψ closed (ρ.push ν) (η.push ξ)
    (Fin.cases imageEdge (fun _ => edge))).mp witness
  have equal : ξ = μ := ((readX ξ).mp forward).eq inside
  refine ⟨ν, (readB ν).mp witness, ?_⟩
  exact congrArg Subtype.val equal ▸ imageEdge

/-- From the two actual critical point sets, construct the source allowed set
    and place the inverse image of the target seed in it. The required
    compatibility is forward transport of forbidden critical points. -/
theoremₛ js_collapsing_allowed_forbidden_critical_pullback_l
    {ω Ω c e X R B R' j allowed critical criticalB Γ ΓB : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (trB : M.TransitiveSet B) (trX : M.TransitiveSet X)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R') (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j)
    (nx : Nonempty {x // M.mem x X})
    (pair : ∀ x y, M.mem x X → M.mem y X → ∃ p, M.mem p X ∧ Pair_d M p x y)
    (nxB : Nonempty {x // M.mem x B})
    (pairB : ∀ x y, M.mem x B → M.mem y B → ∃ p, M.mem p B ∧ Pair_d M p x y)
    (inside : M.MemberSubset Ω X) (heightB : Ra_height_d Ω B)
    (readAllowed : ∀ a, M.mem a allowed ↔
      ∃ ha : M.mem a Ω, ∃ μ : (rt_model_l X nx).Domain,
        (rt_model_l X nx).IsCofinality (rt_pair_l trX nx (ZFC.models_zf_l V).1 pair) μ
          ⟨a, inside a ha⟩ ∧ ¬ M.mem μ.val critical)
    (criticalForward : ∀ ν μ, Rd_entry_d ν μ j → M.mem ν criticalB → M.mem μ critical)
    (allowedΓ : M.MemberSubset Γ allowed)
    (read : ∀ b, M.mem b ΓB ↔ M.mem b Ω ∧ ∃ a, M.mem a Γ ∧ Rd_entry_d b a j) :
    ∃ allowedB, (∀ b, M.mem b allowedB ↔
      ∃ hb : M.mem b Ω, ∃ ν : (rt_model_l B nxB).Domain,
        (rt_model_l B nxB).IsCofinality (rt_pair_l trB nxB (ZFC.models_zf_l V).1 pairB) ν
          ⟨b, ((heightB b).mp hb).1⟩ ∧ ¬ M.mem ν.val criticalB) ∧
      M.MemberSubset ΓB allowedB := by
  have insideB : M.MemberSubset Ω B := fun b hb => ((heightB b).mp hb).1
  obtain_dep ⟨allowedB, readB⟩ := js_stack_allowed_limits_exists_l trB nxB pairB (ZFC.models_zf_l V)
    (critical := criticalB) insideB
  refine ⟨allowedB, readB, ?_⟩
  intro b hbΓ
  obtain_dep ⟨hbΩ, a, haΓ, edge⟩ := (read b).mp hbΓ
  obtain_dep ⟨haΩ, μ, cofinality, avoid⟩ := (readAllowed a).mp (allowedΓ a haΓ)
  obtain_dep ⟨ν, sourceCofinality, cfEdge⟩ :=
    js_collapsing_internal_cofinality_preimage_l V hω trB trX target model map
      nx pair nxB pairB (b := ⟨b, insideB b hbΩ⟩) (a := ⟨a, inside a haΩ⟩) edge cofinality
  exact (readB b).mpr ⟨hbΩ, ν, sourceCofinality, fun bad => avoid (criticalForward _ _ cfEdge bad)⟩

end ForbiddenCriticalPullback

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
