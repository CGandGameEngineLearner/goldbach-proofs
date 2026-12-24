import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxMeasureRoutes.PhalanxPrefixMeasureRoutes
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCritical
import YesMetaZFC.Model.SetTheory.Source.Relation

/-! # 同一个回返测度在短源上的回归性与尾集

《Measures in Mice》2.10 的短源可能只含原测度的各个测试图。
在原鼠内把短源的回归函数改成 `κ → κ` 的实际图，然后应用原正规性。
严格尾集来自原鼠中一列单点补集的同一个测度下的短交。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_tail_family_l
    {ω κ K N R U : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R)
    (lim : M.IsLimitOrdinal κ) (hκ : M.mem κ N) (hU : M.mem U N)
    (normal : Nm_measure_d (M := rt_model_l N ⟨⟨κ, hκ⟩⟩) ⟨κ, hκ⟩ ⟨U, hU⟩)
    (ultra : Sf_ultra_d N κ U) :
    ∀ β, M.mem β κ → ∃ C, M.mem C U ∧ ∀ i, M.mem i C → M.mem β i := by
  let ne : Nonempty {x // M.mem x N} := ⟨⟨κ, hκ⟩⟩
  let W := rt_model_l N ne
  let k : W.Domain := ⟨κ, hκ⟩
  let u : W.Domain := ⟨U, hU⟩
  obtain_dep ⟨c, model⟩ := owner.code
  intro β hβ
  obtain_dep ⟨δ, oδ, succ⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (lim.1.mem hβ)
  obtain_dep ⟨γ, hγ, hβγ⟩ := lim.2.2 β hβ
  have hδ : M.mem δ κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oδ (lim.1.mem hγ) with same | lt | gt
    · exact same.symm ▸ hγ
    · exact lim.1.transitive γ hγ δ lt
    · rcases (succ γ).mp gt with low | same
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) β ((lim.1.mem hβ).transitive γ low β hβγ)).elim
      · have eq := Z.1.eq_of_same_members γ β same
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) β (eq ▸ hβγ)).elim
  have hδN := owner.transitive κ hκ δ hδ
  let ρ : Env M 1 := ⟨fun _ => κ, fun _ => κ⟩
  let φ : BinarySchema 1 := { code := closedₛ .neg (Formula.extensionalEq .newest (.bound 1)) }
  have sat i x : φ.denote ρ i x ↔ x ≠ i := by
    simp only [φ, schema_eval, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq Z.1]; rfl
  obtain_dep ⟨G, D, hGN, hDN, fn, rows⟩ := sc_separation_function_l Z owner.omega owner.transitive
    model owner.theory φ (by simp only [schema_read, φ]; exact .neg (.atom ..)) ρ (fun _ => hκ) hδN hκ
  have row i B (ib : Rd_entry_d i B G) x : M.mem x B ↔ M.mem x κ ∧ x ≠ i :=
    (rows i B ib x).trans (and_congr_right fun _ => sat i x)
  have large i B (ib : Rd_entry_d i B G) : M.mem B U := by
    have hi := lim.1.transitive δ hδ i (fn.bound_l ib).1
    have hiN := owner.transitive κ hκ i hi
    obtain_dep ⟨A, hAN, pair⟩ := (owner.algebra_l (ZF.modelsKP Z)).pair i i hiN hiN
    have singleton x : M.mem x A ↔ x = i :=
      (pair x).trans ⟨fun h => h.elim id id, Or.inl⟩
    have hBN := owner.transitive D hDN B (fn.bound_l ib).2
    rcases ultra.decides A B hAN (fun x hx => ((singleton x).mp hx).symm ▸ hi) hBN
        (fun x => (row i B ib x).trans (and_congr_right fun _ => not_congr (singleton x).symm)) with hA | hB
    · let a : W.Domain := ⟨A, hAN⟩
      let j : W.Domain := ⟨i, hiN⟩
      exact (normal.nonprincipal j a (fun y => (singleton y.val).trans
        ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩) hA).elim
    · exact hB
  have gu := fn.retarget_l large
  let d : W.Domain := ⟨δ, hδN⟩
  let g : W.Domain := ⟨G, hGN⟩
  obtain_dep ⟨C, hC, inter⟩ := normal.complete d hδ g ((rt_fn_l owner.transitive ne Z.1 d u g).mpr gu)
  refine ⟨C.val, hC, fun i hi => ?_⟩
  have hiκ := ultra.base.bounds C.val hC i hi
  let j : W.Domain := ⟨i, owner.transitive κ hκ i hiκ⟩
  have outside (hiδ : M.mem i δ) : False := by
    obtain_dep ⟨B, hBU, ib⟩ := gu.2.1 i hiδ
    let b : W.Domain := ⟨B, owner.transitive U hU B hBU⟩
    have edge := (rt_entry_l owner.transitive ne Z.1 j b g).mpr ib
    exact ((row i B ib i).mp (((inter j).mp hi).2 j hiδ b hBU edge)).2 rfl
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (lim.1.mem hβ) (lim.1.mem hiκ) with same | above | below
  · exact (outside (same ▸ succ.predecessor_mem)).elim
  · exact above
  · exact (outside ((succ i).mpr (.inl below))).elim

/-- 由原鼠内部的同一个回返测度取得短源所需的相对超滤、回归性与严格尾集。 -/
theoremₛ js_phalanx_short_ultrapower_normal_l
    {ω κ K N R X P U : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R)
    (included : M.MemberSubset X N) (lim : M.IsLimitOrdinal κ)
    (hP : M.mem P N) (power : Source_d N κ P) (measure : Js_phalanx_normal_measure_d N κ U) :
    Sf_ultra_d X κ U ∧ Dj_press_down_d X κ U ∧
      ∀ β, M.mem β κ → ∃ V, M.mem V U ∧ ∀ i, M.mem i V → M.mem β i := by
  obtain_dep ⟨hκ, hU, normal⟩ := measure
  obtain_dep ⟨c, model⟩ := owner.code
  let ne : Nonempty {x // M.mem x N} := ⟨⟨κ, hκ⟩⟩
  let W := rt_model_l N ne
  let k : W.Domain := ⟨κ, hκ⟩
  let u : W.Domain := ⟨U, hU⟩
  have ultra := sf_maximal_relative_l Z owner.omega owner.transitive model owner.theory
    ne k u ⟨P, hP⟩ power normal.ultra
  refine ⟨⟨ultra.base, ultra.proper,
    fun A B hA hBX => ultra.upward A B hA (included B hBX),
    fun A B hAX sub hBX => ultra.decides A B (included A hAX) sub (included B hBX)⟩,
    ?_, js_phalanx_tail_family_l Z owner lim hκ hU normal ultra⟩
  intro A f hA hf fn regressive
  have hAN := owner.transitive U hU A hA
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => f), fun _ => κ⟩
  let φ : BinarySchema 2 := {
    code := closedₛ .disj (.conj (.mem (.bound 1) (.bound 2)) (rd_entry0_m (.bound 1) .newest (.bound 3)))
      (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 1))) }
  have sat i y : φ.denote ρ i y ↔ (M.mem i A ∧ Rd_entry_d i y f) ∨ (¬ M.mem i A ∧ y = i) := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_mem_iff, rd_entry0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]; rfl
  obtain_dep ⟨g, hGN, fg, rows⟩ := sc_uniform_source_l Z owner.omega owner.transitive model owner.theory φ
    (by
      simp only [schema_read, φ]
      exact .disj
        (.conj (.mem ..) (rd_entry0_delta_l ..))
        (.conj (.neg (.mem ..)) (.atom ..)))
    ρ (Fin.cases hAN (fun _ => included f hf)) hκ hκ (fun i hi => by
      by_cases h : M.mem i A
      · obtain_dep ⟨y, _, iy⟩ := fn.2.1 i hi
        exact ⟨y, lim.1.transitive i hi y (regressive i y h iy), (sat i y).mpr (.inl ⟨h, iy⟩)⟩
      · exact ⟨i, hi, (sat i i).mpr (.inr ⟨h, rfl⟩)⟩)
  have same i y (hi : M.mem i A) (iy : Rd_entry_d i y g) : Rd_entry_d i y f :=
    ((sat i y).mp (rows i y iy)).elim And.right (fun no => (no.1 hi).elim)
  let a : W.Domain := ⟨A, hAN⟩
  let q : W.Domain := ⟨g, hGN⟩
  obtain_dep ⟨y, V, hy, hV, fiber⟩ := normal.normal a q hA
    ((rt_fn_l owner.transitive ne Z.1 k k q).mpr fg) (fun i v hi iv =>
      regressive i.val v.val hi (same i.val v.val hi ((rt_entry_l owner.transitive ne Z.1 i v q).mp iv)))
  refine ⟨y.val, V.val, hy, hV, fun i hi => ?_⟩
  let t : W.Domain := ⟨i, owner.transitive V.val V.property i hi⟩
  obtain ⟨hiA, edge⟩ := (fiber t).mp hi
  exact same i y.val hiA ((rt_entry_l owner.transitive ne Z.1 t y q).mp edge)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
