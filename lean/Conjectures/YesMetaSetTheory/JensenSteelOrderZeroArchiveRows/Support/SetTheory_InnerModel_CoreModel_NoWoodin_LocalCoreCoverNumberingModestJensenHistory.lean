import Conjectures.YesMetaSetTheory.JensenSteelInternalOrdinalThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCoverNumberingFirstAppearance
import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCoverEarlyNumberingCode
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxInternalSuccessorNumbering


/-!
# 实际编号图的局部 Jensen 历史与零层阻断

本稿保留第 111 轮的有限基历史定义，并证明它在实际内部后继编号下不可满足：
零层自身也是真实宏步，而旧历史的 `predecessor` 会要求 `A ∈ J₀[A] = ∅`。

修订后的生产者不再另给一个新鲜宏步再证明其唯一性。它对固定编号图先调用
`js_cover_first_appearance_l`，直接使用该定理计算出的实际后继边。局部历史只
提供这条边所需的有限基支撑和谓词编码；支撑指标由已分离集合的 Foundation
最小元得到，不重复展开支撑公式。随后仍由 `β × μ` 构造原层载体，并进入原来的
有限真值表代码生产者和最大内部基数消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

section ZeroStepObstruction

variable {ω A R s c empty : M.Domain}

/-- 第 111 轮历史在零层宏步上不可满足。 -/
theorem js_cover_numbering_finite_basis_history_no_zero_step_l
    (empty_empty : ∀ x, ¬ M.mem x empty)
    (empty_s : M.mem empty s) :
    ¬ Js_cover_numbering_finite_basis_history_d Z ω A R s c := by
  intro history
  obtain_dep ⟨X, hX⟩ := ja_value_exists_l (ZF.models_kpi_l Z) A empty
  obtain_dep ⟨Y, step⟩ := ja_step_exists_l (ZF.models_kpi_l Z) A X
  have ax := (history.predecessor empty X Y empty_s hX step).1
  exact ja_zero_l (ZF.models_kpi_l Z) empty_empty hX A ax

/-- 真实内部后继编号排除第 111 轮有限基历史接口。 -/
theorem js_cover_numbering_finite_basis_history_absent_of_successor_l
    {μ Ω K₀ X R A P cH : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (Ωs : M.MemberSubset Ω s)
    (history : Js_cover_numbering_finite_basis_history_d Z ω A P s cH) :
    False := by
  have numbering := js_phalanx_internal_successor_numbering_l Z source next
  have oΩ : M.IsOrdinal Ω := numbering.1
  have μΩ : M.mem μ Ω := numbering.2.1
  obtain_dep ⟨empty, empty_empty, _⟩ := source.omega.1.1
  have emptyΩ : M.mem empty Ω :=
    oΩ.empty_mem_of_nonempty (ZF.modelsKP Z) ⟨μ, μΩ⟩ empty_empty
  exact js_cover_numbering_finite_basis_history_no_zero_step_l Z empty_empty
    (Ωs empty emptyΩ) history

/-- 旧历史的 `appear` 已经直接给出编号图属于顶 Jensen 层。 -/
theorem js_cover_numbering_finite_basis_history_appearance_mem_l
    {f B : M.Domain}
    (history : Js_cover_numbering_finite_basis_history_d Z ω A R s c)
    (os : M.IsOrdinal s) (top : Ja_value_d A s B)
    (bound : Ra_bounded_d s f) : M.mem f B := by
  obtain_dep ⟨b, L, bs, hL, fL⟩ := history.appear f bound
  exact ja_value_mono_l (ZF.models_kpi_l Z) (os.transitive b bs) hL top f fL

end ZeroStepObstruction

section SupportMinimization

variable {A β μ u : M.Domain}

/-- 有限基 `A, β, μ` 在某个 Jensen 层中同时出现的精确谓词。 -/
set_predicate Js_cover_numbering_support_d / js_cover_numbering_support_m
    (A β μ b) in M :=
  ⟪∃ L, Ja_value_d(A,b,L) ∧ A ∈ L ∧ β ∈ L ∧ μ ∈ L⟫

include Z in
/-- 支撑层隶属谓词可在背景 ZF 中分离。 -/
theorem js_cover_numbering_support_separation_l
    {A β μ u : M.Domain} :
    ∃ E, ∀ b, M.mem b E ↔ M.mem b u ∧ Js_cover_numbering_support_d A β μ b := by
  let φ : UnarySchema 4 :=
    ⟨closedₛ js_cover_numbering_support_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 4 :=
    ⟨Fin.cases A (Fin.cases β (Fin.cases μ (fun _ => A))), fun _ => A⟩
  have sat b : φ.denote ρ b ↔ Js_cover_numbering_support_d A β μ b :=
    readₛ js_cover_numbering_support_sat_l ..
  obtain_dep ⟨E, hE⟩ := ZF.separation_exists_d Z φ ρ u
  exact ⟨E, fun b => (hE b).trans (and_congr_right fun _ => sat b)⟩

include Z in
/-- 对实际有界支撑层取严格最小的出现指标。 -/
theorem js_cover_numbering_support_min_l
    {A β μ u : M.Domain}
    (ou : M.IsOrdinal u)
    (witness : ∃ b, M.mem b u ∧ Js_cover_numbering_support_d A β μ b) :
    ∃ b L, M.mem b u ∧ Ja_value_d A b L ∧
      M.mem A L ∧ M.mem β L ∧ M.mem μ L ∧
      ∀ c, M.mem c b → ∀ U, Ja_value_d A c U →
        ¬ (M.mem A U ∧ M.mem β U ∧ M.mem μ U) := by
  obtain_dep ⟨E, hE⟩ :=
    js_cover_numbering_support_separation_l Z (A := A) (β := β) (μ := μ) (u := u)
  obtain_dep ⟨b₀, hb₀, support₀⟩ := witness
  have hb₀E : M.mem b₀ E := (hE b₀).mpr ⟨hb₀, support₀⟩
  obtain_dep ⟨b, hbE, hmin⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨b₀, hb₀E⟩
  obtain_dep ⟨bu, support⟩ := (hE b).mp hbE
  obtain_dep ⟨L, hL, hA, hβ, hμ⟩ := support
  refine ⟨b, L, bu, hL, hA, hβ, hμ, ?_⟩
  intro c hc U hU supportU
  exact hmin c ((hE c).mpr ⟨ou.transitive b bu c hc,
    ⟨U, hU, supportU.1, supportU.2.1, supportU.2.2⟩⟩) hc

end SupportMinimization

section ModestHistory

variable {ω A R s c t T β μ f : M.Domain}

/-- 一张实际编号图所需的局部 Jensen 历史证书。

`top_bounded`、`top_layer` 和 `appears` 给出同一个有界编号图的顶层见证。
两个 `*_at` 字段只约束真正新鲜出现的宏步；它们不把零层误当作活跃宏步，
也不指定首次出现指标。 -/
structure Js_cover_numbering_modest_history_d
    (Z : M.Models ZF) (ω A R s c t T β μ f : M.Domain) : Prop where
  omega : M.IsOmega ω
  top_bounded : M.mem t s
  top_layer : Ja_value_d A t T
  appears : M.mem f T
  support_at : ∀ p a X Y,
    M.IsOrdinal p → M.SuccessorOf a p → Ja_value_d A p X → Ja_step_d A X Y →
    M.mem f Y → ¬ M.mem f X → M.mem a s →
    ∃ b L, M.mem b a ∧ Ja_value_d A b L ∧
      M.mem A L ∧ M.mem β L ∧ M.mem μ L
  predicate_at : ∀ p a X Y,
    M.IsOrdinal p → M.SuccessorOf a p → Ja_value_d A p X → Ja_step_d A X Y →
    M.mem f Y → ¬ M.mem f X → M.mem a s →
    Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R
  β_bounded : M.mem β s
  μ_bounded : M.mem μ s
  injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ

private theorem js_cover_numbering_definable_carrier_l
    {p a X Y : M.Domain}
    (history : Js_cover_numbering_modest_history_d Z ω A R s c t T β μ f)
    (os : M.IsOrdinal s) (as : M.mem a s)
    (op : M.IsOrdinal p) (successor : M.SuccessorOf a p)
    (previous : Ja_value_d A p X) (step : Ja_step_d A X Y)
    (appears : M.mem f Y) (fresh : ¬ M.mem f X) :
    ∃ D, M.mem D X ∧ Ra_bounded_d s D ∧ M.MemberSubset f D ∧
      M.MemberSubset D X ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R ∧ Ra_def_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X D f := by
  obtain_dep ⟨b₀, L₀, ba₀, hL₀, hA₀, hβ₀, hμ₀⟩ :=
    history.support_at p a X Y op successor previous step appears fresh as
  have supportWitness : ∃ b, M.mem b a ∧ Js_cover_numbering_support_d A β μ b :=
    ⟨b₀, ba₀, L₀, hL₀, hA₀, hβ₀, hμ₀⟩
  obtain_dep ⟨b, L, ba, hL, hA, hβ, hμ, _⟩ :=
    js_cover_numbering_support_min_l Z (A := A) (β := β) (μ := μ) (u := a)
      (KP.successor_isOrdinal (ZF.modelsKP Z) op successor) supportWitness
  have predicate : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R :=
    history.predicate_at p a X Y op successor previous step appears fresh as
  have bp : M.MemberSubset b p := by
    rcases (successor b).mp ba with hb | same
    · exact op.transitive b hb
    · exact fun x hx => (same x).mp hx
  have supportX := ja_value_mono_l (ZF.models_kpi_l Z) bp hL previous
  have ax : M.mem A X := supportX A hA
  have βX : M.mem β X := supportX β hβ
  have μX : M.mem μ X := supportX μ hμ
  have closed : Ra_closed_d A X :=
    ja_value_closed_l (ZF.models_kpi_l Z) op previous
  obtain_dep ⟨D, dX, dBound, fD⟩ :=
    js_cover_numbering_product_carrier_l Z closed os βX μX
      history.β_bounded history.μ_bounded history.injection
  have dx : M.MemberSubset D X :=
    fun x hx => ja_value_trans_l (ZF.models_kpi_l Z) previous D dX x hx
  have definable : Ra_def_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X D f :=
    ra_def_of_step_l Z history.omega op previous
      ax step predicate appears fD dx
  exact ⟨D, dX, dBound, fD, dx, predicate, definable⟩

/-- 局部历史实际生产有限基载体、同一编号图的首次出现步和截段代码。 -/
theorem js_cover_numbering_modest_history_production_l
    {B : M.Domain}
    (history : Js_cover_numbering_modest_history_d Z ω A R s c t T β μ f)
    (os : M.IsOrdinal s) (top : Ja_value_d A s B)
    (relationMem : M.mem R B) :
    ∃ a p X Y D, M.mem D X ∧ Ra_bounded_d s D ∧ M.MemberSubset f D ∧
      Ra_def_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X D f ∧
      Js_cover_numbering_first_appearance_step_d A f s a p X Y ∧
      ∃ (n : Nat) (φ : UnarySchema n) (ρ : Env M n) (Q : M.Domain),
        Formula.IsDelta0 φ.code.erase ∧ M.mem Q B ∧
        (∀ i, M.mem (ρ.bound i) B) ∧
        ∀ p, M.mem p f ↔ M.mem p Q ∧ φ.denote ρ p := by
  have appearance := js_cover_first_appearance_l Z (os.mem history.top_bounded)
    history.top_layer history.appears
  obtain_dep ⟨a, p, X, Y, edge⟩ := appearance.edge
  have as : M.mem a s := by
    rcases edge.bound with equal | small
    · exact equal ▸ history.top_bounded
    · exact os.transitive t history.top_bounded a small
  obtain_dep ⟨D, dX, dBound, fD, dx, predicate, definable⟩ :=
    js_cover_numbering_definable_carrier_l Z history os as
      edge.predecessor_ordinal edge.successor edge.previous_layer edge.step edge.appears edge.fresh
  have firstStep : Js_cover_numbering_first_appearance_step_d A f s a p X Y := {
    bound := Or.inr as
    predecessor_ordinal := edge.predecessor_ordinal
    successor := edge.successor
    previous_layer := edge.previous_layer
    step := edge.step
    appears := edge.appears
    fresh := edge.fresh
    minimal := edge.minimal }
  have ps : M.mem p s :=
    os.transitive a as p edge.successor.predecessor_mem
  have xB : M.mem X B := ja_value_mem_l (ZF.models_kpi_l Z) ps edge.previous_layer top
  have dB : M.mem D B := ja_value_trans_l (ZF.models_kpi_l Z) top X xB D dX
  obtain_dep ⟨n, φ, ρ, hΔ, hρ, hchar⟩ :=
    js_cover_def_subset_code_l Z history.omega os top xB relationMem dB dx
      predicate.1 definable
  exact ⟨a, p, X, Y, D, dX, dBound, fD, definable, firstStep,
    n, φ, ρ, D, hΔ, dB, hρ, hchar⟩

end ModestHistory

section ModestConsumer

variable {ω μ Ω c cH K₀ X R K' B R' A P s : M.Domain}

/-- 用局部 Jensen 历史替换不可满足的全局历史，生产同一组选定编号代码。 -/
theoremₛ js_cover_selected_early_numbering_codes_of_modest_steps_l
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R')
    (height : Ra_height_d Ω B)
    (subset : M.MemberSubset B X)
    (os : M.IsOrdinal s) (Ωs : M.MemberSubset Ω s)
    (segment_level : Ja_value_d A s B) (relationMem : M.mem P B)
    (modest : ∀ {β f : M.Domain}, M.mem β Ω → M.mem μ β →
      M.mem f X → M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ →
      ∃ t T, Js_cover_numbering_modest_history_d Z ω A P s cH t T β μ f) :
    Js_cover_selected_early_numbering_codes_d Z X B c R' Ω μ := by
  have numbering := js_phalanx_internal_successor_numbering_l Z source next
  have oΩ : M.IsOrdinal Ω := numbering.1
  have μΩ : M.mem μ Ω := numbering.2.1
  have oμ : M.IsOrdinal μ := oΩ.mem μΩ
  refine ⟨model, subset, ?_⟩
  intro β βΩ
  have oβ : M.IsOrdinal β := oΩ.mem βΩ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oβ oμ with equal | small | large
  · obtain_dep ⟨f, fB, inj⟩ :=
      js_cover_small_numbering_mem_l Z segment oΩ μΩ height βΩ (Or.inl equal)
    obtain_dep ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_numbering_code_of_mem_l Z segment height βΩ fB inj
    exact ⟨f, subset f fB, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩
  · obtain_dep ⟨f, fB, inj⟩ :=
      js_cover_small_numbering_mem_l Z segment oΩ μΩ height βΩ (Or.inr small)
    obtain_dep ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_numbering_code_of_mem_l Z segment height βΩ fB inj
    exact ⟨f, subset f fB, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩
  · obtain_dep ⟨f, fX, inj⟩ := numbering.2.2.2.2 β βΩ
    obtain_dep ⟨t, T, modestHistory⟩ := modest βΩ large fX inj
    obtain_dep ⟨_a, _p, _Xlayer, _Ylayer, _D, _dX, _dBound, _fD, _definable, _firstStep,
      n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_numbering_modest_history_production_l Z
        modestHistory os segment_level relationMem
    exact ⟨f, fX, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩

end ModestConsumer

section LargestCardinalConsumer

variable {ω μ Ω c cH K₀ X R K' B R' A P s : M.Domain}

/-- 局部生产进入原最大内部基数消费者；没有另造首次出现证据。 -/
theoremₛ js_cover_truncation_largest_cardinal_of_modest_steps_l
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R')
    (height : Ra_height_d Ω B)
    (subset : M.MemberSubset B X)
    (os : M.IsOrdinal s) (Ωs : M.MemberSubset Ω s)
    (segment_level : Ja_value_d A s B) (relationMem : M.mem P B)
    (modest : ∀ {β f : M.Domain}, M.mem β Ω → M.mem μ β →
      M.mem f X → M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ →
      ∃ t T, Js_cover_numbering_modest_history_d Z ω A P s cH t T β μ f)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) μ) :
    Js_internal_cardinal_d Z segment μ ∧ Js_phalanx_largest_cardinal_d Z B μ := by
  have early := js_cover_selected_early_numbering_codes_of_modest_steps_l Z source next
    segment model height subset os Ωs segment_level relationMem modest
  exact js_cover_selected_truncation_largest_cardinal_l Z source next segment height early cardμ

end LargestCardinalConsumer

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
