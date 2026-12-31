import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCoverEarlyNumberingCode
import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.JensenNameSupport_PredicateDefinability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetHull


/-!
# 实际编号图的首次出现与有限基载体

本稿不修改 `Js_cover_numbering_name_candidate_d`，也不使用 `Ra_first_gap_d`。
后者最小化的是某个有界新集合的出现，可能见证另一张图；这里固定实际选出的
单射 `f : β → μ`，只最小化谓词 `b ↦ ∃ Y, Ja_value_d R b Y ∧ f ∈ Y`。

首次出现指标由 ZF 分离和序数最小元直接得到。极限指标由 `ja_limit_l` 排除，
零指标由 `ja_zero_l` 排除，因此指标是后继，并由 `ja_successor_l` 得到原层到
宏后继的真实 `Ja_step_d` 边。`Js_cover_numbering_finite_basis_history_d` 精确
隔离有限基闭包的可接受性前提：有界集合在历史中确实出现，每个实际前驱层有
谓词编码，且每个新有界集合在该前驱层有一个有界载体。编号图另有由 `β × μ`
给出的具体载体构造。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u

variable {M : Structure.{u}} (Z : M.Models ZF)

section Appearance

variable {R f s L : M.Domain}

/-- 固定编号图 `f` 的层隶属谓词；它在背景 ZF 中可分离。 -/
set_predicate Js_cover_layer_appearance_d / js_cover_layer_appearance_m (R f b) in M :=
  ⟪∃ Y, Ja_value_d(R,b,Y) ∧ f ∈ Y⟫

include Z in
/-- 把首次出现候选从 `s` 中分离出来；不使用任何全局首次 gap。 -/
theorem js_cover_layer_appearance_separation_l
    :
    ∃ E, ∀ b, M.mem b E ↔ M.mem b s ∧ Js_cover_layer_appearance_d R f b := by
  let φ : UnarySchema 2 := ⟨closedₛ js_cover_layer_appearance_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases R (fun _ => f), fun _ => R⟩
  have sat b : φ.denote ρ b ↔ Js_cover_layer_appearance_d R f b :=
    readₛ js_cover_layer_appearance_sat_l ..
  obtain_dep ⟨E, hE⟩ := ZF.separation_exists_d Z φ ρ s
  refine ⟨E, fun b => (hE b).trans (and_congr_right fun _ => sat b)⟩

/-- 同一编号图首次出现时的实际后继边及其严格最小性。 -/
structure Js_cover_numbering_first_appearance_step_d
    (R f s a p X Y : M.Domain) : Prop where
  bound : a = s ∨ M.mem a s
  predecessor_ordinal : M.IsOrdinal p
  successor : M.SuccessorOf a p
  previous_layer : Ja_value_d R p X
  step : Ja_step_d R X Y
  appears : M.mem f Y
  fresh : ¬ M.mem f X
  minimal : ∀ b, M.mem b a → ∀ U, Ja_value_d R b U → ¬ M.mem f U

/-- 固定该编号图的层隶属见证和首次出现证书。 -/
structure Js_cover_numbering_first_appearance_d
    (R f s : M.Domain) : Prop where
  ordinal : M.IsOrdinal s
  top : ∃ L, Ja_value_d R s L ∧ M.mem f L
  edge : ∃ a p X Y, Js_cover_numbering_first_appearance_step_d R f s a p X Y

include Z in
/-- 对固定单射图最小化出现指标，并证明指标为后继且给出真实宏后继边。 -/
theorem js_cover_first_appearance_l
    {L : M.Domain}
    (os : M.IsOrdinal s) (top : Ja_value_d R s L) (fL : M.mem f L) :
    Js_cover_numbering_first_appearance_d R f s := by
  let φ : UnarySchema 2 := ⟨closedₛ js_cover_layer_appearance_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases R (fun _ => f), fun _ => R⟩
  have sat b : φ.denote ρ b ↔ Js_cover_layer_appearance_d R f b :=
    readₛ js_cover_layer_appearance_sat_l ..
  have witness : φ.denote ρ s := (sat s).mpr ⟨L, top, fL⟩
  obtain_dep ⟨a, oa, ha, hmin⟩ := ZF.ordinal_min_l Z φ ρ os witness
  have below : a = s ∨ M.mem a s := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa os with eq | small | large
    · exact Or.inl eq
    · exact Or.inr small
    · exact (hmin s large witness).elim
  obtain_dep ⟨Y, hY, fY⟩ := (sat a).mp ha
  rcases oa.classify Z.1 with zero | ⟨p, op, hpa⟩ | limit
  · exact (ja_zero_l (ZF.models_kpi_l Z) zero hY f fY).elim
  · obtain_dep ⟨X, hX⟩ := ja_value_exists_l (ZF.models_kpi_l Z) R p
    have step : Ja_step_d R X Y := ja_successor_l (ZF.models_kpi_l Z) op hpa hX hY
    have fresh : ¬ M.mem f X := by
      intro fX
      exact hmin p hpa.predecessor_mem ((sat p).mpr ⟨X, hX, fX⟩)
    refine ⟨os, ⟨L, top, fL⟩, ?_⟩
    refine ⟨a, p, X, Y, ⟨below, op, hpa, hX, step, fY, fresh, ?_⟩⟩
    exact fun b hb U hU fU => hmin b hb ((sat b).mpr ⟨U, hU, fU⟩)
  · obtain_dep ⟨b, hb, X, hX, fX⟩ := (ja_limit_l (ZF.models_kpi_l Z) limit hY f).mp fY
    exact (hmin b hb ((sat b).mpr ⟨X, hX, fX⟩)).elim

end Appearance

section FiniteBasisHistory

variable {ω A R s c : M.Domain}

/-- 有限基历史必须提供的确切可接受性前提。

`appear` 只要求有界集合在某个较低层出现；`predecessor` 给出实际前驱层的
谓词编码；`carrier` 给出该前驱层中的有界载体。没有 `η`、全局 gap、指定的
`a/X/Y/D`，也没有把编号图本身当作参数。 -/
structure Js_cover_numbering_finite_basis_history_d
    (ω A R s c : M.Domain) : Prop where
  omega : M.IsOmega ω
  appear : ∀ f, Ra_bounded_d s f →
    ∃ b L, M.mem b s ∧ Ja_value_d A b L ∧ M.mem f L
  predecessor : ∀ a X Y, M.mem a s → Ja_value_d A a X → Ja_step_d A X Y →
    M.mem A X ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R
  carrier : ∀ a X Y f, M.mem a s → Ja_value_d A a X → Ja_step_d A X Y →
    M.mem f Y → ¬ M.mem f X → Ra_bounded_d s f →
    ∃ D, M.mem D X ∧ Ra_bounded_d s D ∧ M.MemberSubset f D

/-- 实际生产：首次出现指标、后继前驱、宏后继边和有界载体同时返回。

这里的严格性来自 `appear` 已给出一个更低出现层；最小元不可能等于顶指标。 -/
theorem js_cover_numbering_first_appearance_with_carrier_l
    {f : M.Domain}
    (history : Js_cover_numbering_finite_basis_history_d Z ω A R s c)
    (os : M.IsOrdinal s) (bound : Ra_bounded_d s f) :
    ∃ a p X Y D,
      M.mem a s ∧ M.IsOrdinal p ∧ M.SuccessorOf a p ∧
      Ja_value_d A p X ∧ Ja_step_d A X Y ∧
      M.mem f Y ∧ ¬ M.mem f X ∧
      (∀ b, M.mem b a → ∀ V, Ja_value_d A b V → ¬ M.mem f V) ∧
      M.mem D X ∧ Ra_bounded_d s D ∧ M.MemberSubset f D := by
  obtain_dep ⟨B, hB⟩ := ja_value_exists_l (ZF.models_kpi_l Z) A s
  obtain_dep ⟨b, L, bs, hL, fL⟩ := history.appear f bound
  have fB : M.mem f B := ja_value_mono_l (ZF.models_kpi_l Z) (os.transitive b bs) hL hB f fL
  have appearance := js_cover_first_appearance_l Z os hB fB
  obtain_dep ⟨a, p, X, Y, edge⟩ := appearance.edge
  obtain ⟨below, op, hpa, hX, step, fY, fresh, minimal⟩ := edge
  have as : M.mem a s := by
    rcases below with equal | small
    · subst a
      exact (minimal b bs L hL fL).elim
    · exact small
  have ps : M.mem p s := os.transitive a as p hpa.predecessor_mem
  obtain_dep ⟨D, dX, dBound, fD⟩ := history.carrier p X Y f ps hX step fY fresh bound
  exact ⟨a, p, X, Y, D, as, op, hpa, hX, step, fY, fresh, minimal, dX, dBound, fD⟩

/-- 首次出现证据的实际消费者：在原层有限真值表上产生截段内的 `Δ₀` 代码。 -/
theorem js_cover_numbering_code_of_finite_basis_history_l
    {f B : M.Domain}
    (history : Js_cover_numbering_finite_basis_history_d Z ω A R s c)
    (os : M.IsOrdinal s) (top : Ja_value_d A s B) (relationMem : M.mem R B)
    (bound : Ra_bounded_d s f) :
    ∃ (n : Nat) (φ : UnarySchema n) (ρ : Env M n) (Q : M.Domain),
      Formula.IsDelta0 φ.code.erase ∧ M.mem Q B ∧
      (∀ i, M.mem (ρ.bound i) B) ∧
      ∀ p, M.mem p f ↔ M.mem p Q ∧ φ.denote ρ p := by
  obtain_dep ⟨a, p, X, Y, D, as, _op, hpa, hX, step, fY, _fresh, _minimal,
    dX, _dBound, fD⟩ :=
    js_cover_numbering_first_appearance_with_carrier_l Z history os bound
  have ps : M.mem p s := os.transitive a as p hpa.predecessor_mem
  obtain_dep ⟨aX, predicate⟩ := history.predecessor p X Y ps hX step
  have dx : M.MemberSubset D X := fun x hx => ja_value_trans_l (ZF.models_kpi_l Z) hX D dX x hx
  have xB : M.mem X B := ja_value_mem_l (ZF.models_kpi_l Z) ps hX top
  have dB : M.mem D B := ja_value_trans_l (ZF.models_kpi_l Z) top X xB D dX
  have definable : Ra_def_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c X D f :=
    ra_def_of_step_l Z history.omega (os.mem ps) hX aX step predicate fY fD dx
  obtain_dep ⟨n, φ, ρ, hΔ, hρ, hchar⟩ :=
    js_cover_def_subset_code_l Z history.omega os top xB relationMem dB dx predicate.1 definable
  exact ⟨n, φ, ρ, D, hΔ, dB, hρ, hchar⟩

end FiniteBasisHistory

section GraphCarrier

variable {β μ f s X A : M.Domain}

/-- 实际单射图由 `β`、`μ` 的有限基闭包容纳；不需要 `f` 属于原层。 -/
theorem js_cover_numbering_graph_bound_l
    (os : M.IsOrdinal s) (βs : M.mem β s) (μs : M.mem μ s)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ) : Ra_bounded_d s f := by
  refine Or.inr fun p hp => ?_
  have fn := fn0_of_function_l (ZF.modelsKP Z) inj.1
  obtain_dep ⟨x, xβ, y, yμ, tag⟩ := fn.1 p hp
  exact ⟨x, os.transitive β βs x xβ, y, os.transitive μ μs y yμ, tag⟩

/-- 当前驱层已含 `β` 和 `μ` 时，`β × μ` 是编号图在原层中的具体有界载体。

一般的 `history.carrier` 仍须由实际精细结构理论实例化；本引理覆盖图自身
所需的有限基，并精确指出还需哪一条前驱层成员性。 -/
theorem js_cover_numbering_product_carrier_l
    (closed : Ra_closed_d A X) (os : M.IsOrdinal s)
    (βX : M.mem β X) (μX : M.mem μ X)
    (βs : M.mem β s) (μs : M.mem μ s)
    (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f β μ) :
    ∃ D, M.mem D X ∧ Ra_bounded_d s D ∧ M.MemberSubset f D := by
  obtain_dep ⟨D, dX, product⟩ := ja_prod_l (ZF.modelsKP Z) closed.1 βX μX
  have fn := fn0_of_function_l (ZF.modelsKP Z) inj.1
  refine ⟨D, dX, ?_, ?_⟩
  · refine Or.inr fun p hp => ?_
    obtain_dep ⟨x, xβ, y, yμ, tag⟩ := (product p).mp hp
    exact ⟨x, os.transitive β βs x xβ, y, os.transitive μ μs y yμ, tag⟩
  · intro p hp
    obtain_dep ⟨x, xβ, y, yμ, tag⟩ := fn.1 p hp
    exact (product p).mpr ⟨x, xβ, y, yμ, tag⟩

end GraphCarrier

section Consumer

variable {ω μ Ω c cH K₀ X R K' B R' A P s : M.Domain}

/-- 实际后继正确性选出的编号进入有限基历史生产者；低段仍走原恒等注入分支。

与旧 `named` 接口相比，这里不再逐 `β` 外给名字候选、全局 gap、前驱层、宏后继
或有界载体；这些数据由首次出现定理和历史前提实际生产。 -/
theorem js_cover_selected_early_numbering_codes_of_finite_basis_history_l
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R')
    (height : Ra_height_d Ω B)
    (subset : M.MemberSubset B X)
    (os : M.IsOrdinal s) (Ωs : M.MemberSubset Ω s)
    (segment_level : Ja_value_d A s B) (relationMem : M.mem P B)
    (history : Js_cover_numbering_finite_basis_history_d Z ω A P s cH) :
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
    have bound : Ra_bounded_d s f :=
      js_cover_numbering_graph_bound_l Z os (Ωs β βΩ) (Ωs μ μΩ) inj
    obtain_dep ⟨n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩ :=
      js_cover_numbering_code_of_finite_basis_history_l Z history os segment_level relationMem bound
    exact ⟨f, fX, inj, n, φ, ρ, Q, hΔ, QB, hρ, hchar⟩

/-- 上述生产者的真实下游消费者：恢复截段中的同一编号，并证明最大内部基数性。 -/
theorem js_cover_truncation_largest_cardinal_of_finite_basis_history_l
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X R)
    (next : Js_internal_cardinal_successor_d Z X μ Ω)
    (segment : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' B R')
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c B R')
    (height : Ra_height_d Ω B)
    (subset : M.MemberSubset B X)
    (os : M.IsOrdinal s) (Ωs : M.MemberSubset Ω s)
    (segment_level : Ja_value_d A s B) (relationMem : M.mem P B)
    (history : Js_cover_numbering_finite_basis_history_d Z ω A P s cH)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) μ) :
    Js_internal_cardinal_d Z segment μ ∧ Js_phalanx_largest_cardinal_d Z B μ := by
  have early := js_cover_selected_early_numbering_codes_of_finite_basis_history_l Z source next
    segment model height subset os Ωs segment_level relationMem history
  exact js_cover_selected_truncation_largest_cardinal_l Z source next segment height early cardμ

end Consumer

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
