import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_CoverReflectedMeasure
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroNativeArchiveReadback.Support.ComparisonSupport_PhalanxCoverAppendExchange
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit

/-! # 追加反射根时的跨根稳定性

Jensen–Steel Claim 5.5。沿原 `G` 表中从 `W` 到 `Mᵢ` 的腿运送内部
最短共尾图的定义域。新交换表包括末节点的新值，因此同一论证也处理末节点
为坍塌 weasel 的情形。反例的可测点从反射根的实际隶属关系读进反塌缩图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_cofinal_map_delta_l {n} (f a b : Term n) :
    Formula.IsDelta0 (js_cofinal_map_m f a b) := by
  exact .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.mem ..)))))

/-- 原图运送内部共尾数。存在量词和排除较短图的量词都在各自模型中解释。 -/
theoremₛ js_phalanx_internal_cofinality_image_l
    {ω c d X R Y S j η η' γ γ' : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (ηη' : Rd_entry_d η η' j) (γγ' : Rd_entry_d γ γ' j)
    (cf : Js_internal_cofinality_d X η γ) : Js_internal_cofinality_d Y η' γ' := by
  let φ : Formula 1 2 := .conj
    (.existsE (js_cofinal_map_m .newest (.bound 1) (.bound 2)))
    (Formula.forallMem .newest (.neg (.existsE (js_cofinal_map_m .newest (.bound 1) (.bound 3)))))
  let env {U : M.Domain} (ne : Nonempty {x : M.Domain // M.mem x U})
      (a b : (rt_model_l U ne).Domain) : Env (rt_model_l U ne) 2 :=
    ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  have read {U : M.Domain} (tr : M.TransitiveSet U)
      (ne : Nonempty {x : M.Domain // M.mem x U}) (a b : (rt_model_l U ne).Domain) :
      Formula.satisfies (env ne a b) φ ↔
        (∃ s, M.mem s U ∧ Js_cofinal_map_d s a.val b.val) ∧
          ∀ d s, M.mem d a.val → M.mem s U → ¬ Js_cofinal_map_d s d b.val := by
    have atDomain (f : (rt_model_l U ne).Domain) :
        Formula.satisfies ((env ne a b).push f) (js_cofinal_map_m .newest (.bound 1) (.bound 2)) ↔
          Js_cofinal_map_d f.val a.val b.val :=
      (rt_model_delta_l tr ne (js_cover_cofinal_map_delta_l .newest (.bound 1) (.bound 2))
        ((env ne a b).push f)).trans (js_cofinal_map_sat_l Z.1 ..)
    have atShort (d f : (rt_model_l U ne).Domain) :
        Formula.satisfies (((env ne a b).push d).push f) (js_cofinal_map_m .newest (.bound 1) (.bound 3)) ↔
          Js_cofinal_map_d f.val d.val b.val :=
      (rt_model_delta_l tr ne (js_cover_cofinal_map_delta_l .newest (.bound 1) (.bound 3))
        (((env ne a b).push d).push f)).trans (js_cofinal_map_sat_l Z.1 ..)
    simp only [φ, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff, atDomain, atShort]
    constructor
    · intro h
      obtain_dep ⟨f, hf⟩ := h.1
      exact ⟨⟨f.val, f.property, hf⟩, fun d s da sU hs =>
        h.2 ⟨d, tr a.val a.property d da⟩ da ⟨⟨s, sU⟩, hs⟩⟩
    · intro h
      obtain_dep ⟨s, sU, hs⟩ := h.1
      exact ⟨⟨⟨s, sU⟩, hs⟩, fun d da ⟨f, hf⟩ => h.2 d.val f.val da f.property hf⟩
  let a : {x // M.mem x X} := ⟨η, cf.member⟩
  let a' : {x // M.mem x Y} := ⟨η', map.1.1.output_mem_of_pairMember ηη'⟩
  let nx : Nonempty {x // M.mem x X} := ⟨a⟩
  let ny : Nonempty {x // M.mem x Y} := ⟨a'⟩
  let b : (rt_model_l X nx).Domain := ⟨γ, map.1.1.input_mem_of_pairMember γγ'⟩
  let b' : (rt_model_l Y ny).Domain := ⟨γ', map.1.1.output_mem_of_pairMember γγ'⟩
  let left := env nx a b
  let right := env ny a' b'
  have move := smap_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw mx.1 my.1 map φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    ⟨left.bound, left.free⟩ ⟨right.bound, right.free⟩ (Fin.cases ηη' (fun _ => γγ'))
  obtain ⟨cofinal, least⟩ := (read ty ny a' b').mp ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) my ny φ right).mpr
    (move.mp ((smem_formula_l (kp_pair_l (ZF.modelsKP Z)) mx nx φ left).mp ((read tx nx a b).mpr ⟨cf.cofinal, cf.least⟩))))
  exact ⟨map.ordinal_l Z hw tx ty mx my ηη' cf.ordinal, a'.property,
    (map.limit_l Z hw tx ty mx my γγ').mp cf.limit, cofinal, least⟩

include Z in
private theoremₛ js_cover_internal_cf_unique_l {P η η' γ : M.Domain}
    (left : Js_internal_cofinality_d P η γ) (right : Js_internal_cofinality_d P η' γ) : η = η' := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) left.ordinal right.ordinal with eq | lt | gt
  · exact eq
  · obtain_dep ⟨f, fP, cofinal⟩ := left.cofinal
    exact (right.least η f lt fP cofinal).elim
  · obtain_dep ⟨f, fP, cofinal⟩ := right.cofinal
    exact (left.least η' f gt fP cofinal).elim

/-- Claim 5.5 的新跨根条件。使用原迭代图中的实际箭头和扩展交换表中的
    实际条目。后继基数的上界把候选点放到反射根内及 `κ` 以下。 -/
theoremₛ js_cover_appended_measurable_excluded_l
    {ω a s t T Q G E L D L' Ebar Wbar κ W R P S c d i j γ Γ η₀ η δ cut ν
      N V A B π H critPoint critImage κ' : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (appended : Js_cover_appended_exchanges_d Z t s Q E L L' Ebar Wbar κ)
    (exchange : Rd_entry_d i cut L') (cRow : Rd_entry_d a c Q) (dRow : Rd_entry_d i d Q)
    (tw : M.TransitiveSet W) (tp : M.TransitiveSet P)
    (cw : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (cp : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S) (leg : It_map_d G a i j)
    (γImage : Rd_entry_d γ Γ j) (initial : Js_internal_cofinality_d W η₀ γ)
    (target : Js_internal_cofinality_d P η Γ)
    (next : Js_internal_cardinal_successor_d Z P η δ) (bound : δ = cut ∨ M.mem δ cut)
    (initialCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η₀)
    (continuous : ∀ y, M.mem y η → ∃ x z, M.mem x η₀ ∧ Rd_entry_d x z j ∧ M.mem y z)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π critPoint critImage)
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (contains : ∀ x, (x = ν ∨ M.mem x ν) → M.mem x H) (closed : Ec_closed_d ν H)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (aw : Sc_algebra_d W)
    (weaselImage : Rd_entry_d Wbar W π) (cutImage : Rd_entry_d κ κ' π)
    (stable : ∀ μ (μW : M.mem μ W), M.mem μ κ' → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ →
      ¬ Measurable_d (rt_pair_l tw ⟨⟨μ, μW⟩⟩ Z.1 aw.pair) ⟨μ, μW⟩) :
    ∃ ηWbar : M.mem η Wbar,
      ¬ Measurable_d (rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  have map := maps.typed a i j c W R d P S leg cRow dRow cw.1 cp.1
  obtain_dep ⟨e, _, ηe⟩ := map.1.1.2.2 η₀ initial.member
  have imageCf := js_phalanx_internal_cofinality_image_l Z maps.omega tw tp cw cp map ηe γImage initial
  have same := js_cover_internal_cf_unique_l Z imageCf target
  have ηImage : Rd_entry_d η₀ η j := same ▸ ηe
  obtain ⟨cutBound, cutWbar, _⟩ := appended.cardinals i cut exchange
  have oCut : M.IsOrdinal cut := cutBound.elim (fun eq => eq.symm ▸ appended.ordinal) appended.ordinal.mem
  obtain_dep ⟨_, _, _, _, nextCardinal⟩ := next
  have ηδ : M.mem η δ := nextCardinal.2.1
  have ηCut : M.mem η cut := bound.elim (fun eq => eq ▸ ηδ) (fun lt => oCut.transitive δ lt η ηδ)
  have ηκ : M.mem η κ := cutBound.elim (fun eq => eq ▸ ηCut)
    (fun lt => appended.ordinal.transitive cut lt η ηCut)
  have ηWbar := tbar cut cutWbar η ηCut
  have reflection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain ⟨_, _, _, _, _, _, f⟩ := emb
    exact f.1.1
  have ηN := tn Wbar (reflection.input_mem_of_pairMember weaselImage) η ηWbar
  obtain_dep ⟨η', _, ηη'⟩ := reflection.2.2 η ηN
  exact ⟨ηWbar, js_cover_reflected_measurable_excluded_l Z maps.omega tw tp cw cp map ηImage initialCf
    continuous tn tv emb crit hull contains closed tbar abar aw weaselImage ηη' cutImage ηκ ηWbar stable⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
