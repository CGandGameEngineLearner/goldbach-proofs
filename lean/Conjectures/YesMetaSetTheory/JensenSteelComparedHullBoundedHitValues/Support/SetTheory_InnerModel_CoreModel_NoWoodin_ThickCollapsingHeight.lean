import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickCollapsingTrace
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullCollapse
import YesMetaZFC.SetTheory.Collapse.OrdinalParameter
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness

/-! # 坍缩 weasel 的 Def^W 坍塌高度

Jensen–Steel 引理 4.31 的坍缩分支。已选种子在整个原高度上无界，
同一厚壳交含这个种子的序数迹。实际逆坍塌把坍塌模型的序数部分映
到原高度。正则性给出所需下界，保序性给出精确高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

private theoremₛ js_thick_collapse_ordinal_height_l (Z : M.Models ZF)
    {ω Ω X Q B c R e R' F j : M.Domain}
    (hω : M.IsOmega ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (trX : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (height : Ra_height_d Ω X) (trB : M.TransitiveSet B) (collapse : Mc_iso_d Q B F)
    (reverse : ∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) y x j ↔ Rd_entry_d x y F)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) e B R')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω e c B X j)
    (cofinal : ∀ b, M.mem b Ω → ∃ a, M.mem a Ω ∧ M.mem a Q ∧ M.mem b a) :
    Ra_height_d Ω B := by
  let Kp := ZF.modelsKP Z
  let I := kp_pair_l Kp
  have oΩ := regular.isCardinal.1
  obtain_dep ⟨μ, oμ, part⟩ := KP.ordinal_part_l Kp trB
  rcases KP.ordinal_trichotomy_l Kp oμ oΩ with eq | μΩ | Ωμ
  · exact eq ▸ part
  · obtainₛ J, restriction := ⟪j ↾ μ⟫ using I
    have restricted := restriction.isSetFunctionFromTo map.1.1 (fun a ha => ((part a).mp ha).1)
    have fn : M.IsSetFunctionFromTo I J μ Ω := by
      refine ⟨restricted.1, restricted.2.1, ?_⟩
      intro a aμ
      obtain_dep ⟨b, bX, ab⟩ := restricted.2.2 a aμ
      have edge : Rd_entry_d a b j := ((restriction.2 a b).mp ab).2
      have ob := map.ordinal_l Z hω trB trX target model edge ((part a).mp aμ).2
      exact ⟨b, (height b).mpr ⟨bX, ob⟩, ab⟩
    obtainₛ A, range := ⟪ranₛ(J)⟫ using I via fn
    obtain_dep ⟨b, bΩ, bound⟩ := (regular.range_bounded_of_domain_mem Z I μΩ fn range).exists_bound
    obtain_dep ⟨a, aΩ, aQ, ba⟩ := cofinal b bΩ
    obtain_dep ⟨y, yB, ay⟩ := collapse.function.2.1 a aQ
    have oy := (mc_value_ordinal_bound_l (ZF.models_kpi_l Z) (oΩ.mem aΩ)
      (collapse.toMc_map_d.canonical_l (ZF.models_kpi_l Z) trB ay)).1
    have yμ := (part y).mpr ⟨yB, oy⟩
    have ya : M.PairMember I y a J := (restriction.2 y a).mpr ⟨yμ, (reverse a y).mpr ay⟩
    rcases bound a ((range a).mpr ⟨y, ya⟩) with same | ab
    · exact (KP.mem_irrefl_d Kp b (same ▸ ba)).elim
    · exact (KP.mem_irrefl_d Kp b ((oΩ.mem bΩ).transitive a ab b ba)).elim
  · have ΩX := map.ordinal_mem_l Z hω trB trX target model ((part Ω).mp Ωμ).1 oΩ
    exact (KP.mem_irrefl_d Kp Ω ((height Ω).mpr ⟨ΩX, oΩ⟩)).elim

variable (V : M.Models ZFC)

/-- 坍缩 weasel 的厚壳交的原传递坍塌具有精确高度 Ω。
    同时给出实际的强厚种子、全序数迹、坍塌和逆图。 -/
theoremₛ js_thick_collapsing_height_l
    {ω Ω τ X allowed T D K base c R p C S T₀ D₀ K₀ κ J γ : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X γ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T) (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ U Q Γ H B F j e R', (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω τ allowed Γ ∧ M.MemberSubset Γ base ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Γ H ∧ (∀ x, M.mem x Ω → (M.mem x H ↔ M.mem x Q)) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧ (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j ∧ Ra_height_d Ω B ∧
      ∀ B' F', M.TransitiveSet B' → Mc_iso_d Q B' F' → (B = B' ∧ F = F') := by
  obtain_dep ⟨U, Q, Γ, H, spec, definition, strong, Γbase, hull, trace⟩ :=
    js_thick_collapsing_trace_l V hω regularΩ regularτ ωΩ τΩ height top baseThick src largest model graph
      skolem labels rows
  obtain_dep ⟨Q', B, F, j, e, R', definition', trB, collapse, _, reverse, target, map, unique⟩ :=
    js_thick_def_collapse_l (ZFC.models_zf_l V) hω src.transitive model (U := U) graph skolem labels rows
  have same := V.1.eq_of_same_members Q' Q (fun x => (definition' x).trans (definition x).symm)
  subst Q'
  have cofinal (b : M.Domain) (bΩ : M.mem b Ω) :
      ∃ a, M.mem a Ω ∧ M.mem a Q ∧ M.mem b a := by
    obtain_dep ⟨a, aΓ, ba⟩ := strong.1.2.1 b bΩ
    have aΩ := strong.1.1 a aΓ
    exact ⟨a, aΩ, (trace a aΩ).mp (hull.1 a aΓ), ba⟩
  exact ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull, trace, trB, collapse, reverse,
    target, map, js_thick_collapse_ordinal_height_l (ZFC.models_zf_l V) hω regularΩ src.transitive model height trB
      collapse reverse target map cofinal, unique⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
