import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxMeasureRoutes.PhalanxPrefixMeasureRoutes
import YesMetaZFC.Model.SetTheory.Source.Relation
import YesMetaZFC.SetTheory.Filter.Projection

/-! # 回返的原正规测度与内部测试列

见 Jensen–Steel 引理 4.8(2) 与《Measures in Mice》推论 2.10。
原节点内的两张函数图给出代表和测试集。一次有界分离构造逆像列，
由回返的同一个测度的完备性得到精确交集及同时命中每项测试的坐标。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_measure_pullback_sequence_l
    {ω Λ K X R κ U μ F G : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (hκ : M.mem κ X) (hμ : M.mem μ X)
    (hF : M.mem F X) (hG : M.mem G X)
    (representatives : Fn0_d μ X F) (tests : Fn0_d μ X G)
    (large : ∀ i f A, Rd_entry_d i f F → Rd_entry_d i A G →
      ∃ C, M.mem C U ∧ Pull_d κ f A C) :
    ∃ J, M.mem J X ∧ Fn0_d μ U J ∧
      ∀ i f A C, Rd_entry_d i f F → Rd_entry_d i A G → Rd_entry_d i C J → Pull_d κ f A C := by
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨B, hB, rangeF⟩ := sc_range_source_l Z source.omega source.transitive model source.theory hF
  obtain_dep ⟨D, hD, rangeG⟩ := sc_range_source_l Z source.omega source.transitive model source.theory hG
  let ρ : Env M 4 := ⟨Fin.cases B (Fin.cases D (Fin.cases F (fun _ => G))), fun _ => κ⟩
  let φ : BinarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 4) (Formula.existsMem .newest
      (.conj (rd_entry0_m (.bound 4) (.bound 2) (.bound 7))
        (.conj (rd_entry0_m (.bound 4) (.bound 1) (.bound 8))
          (rd_entry0_m (.bound 3) .newest (.bound 2)))))) }
  have read i x : φ.denote ρ i x ↔ ∃ f, M.mem f B ∧ ∃ A, M.mem A D ∧
      ∃ y, M.mem y A ∧ Rd_entry_d i f F ∧ Rd_entry_d i A G ∧ Rd_entry_d x y f := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨J, _, hJ, _, fn, rows⟩ := sc_separation_function_l Z source.omega source.transitive model source.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
        (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))
    ρ (Fin.cases hB (Fin.cases hD (Fin.cases hF (fun _ => hG)))) hμ hκ
  have functionF := fn0_function_l (ZF.modelsKP Z) representatives
  have functionG := fn0_function_l (ZF.modelsKP Z) tests
  have row i f A C (hiF : Rd_entry_d i f F) (hiG : Rd_entry_d i A G)
      (hiJ : Rd_entry_d i C J) : Pull_d κ f A C := by
    intro x
    change M.mem x C ↔ M.mem x κ ∧ ∃ y, M.mem y A ∧ Rd_entry_d x y f
    rw [rows i C hiJ x, read i x]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨f', _, A', _, y, hy, hiF', hiG', hxy⟩
      have sameF := functionF.1.2 i f' f hiF' hiF
      have sameG := functionG.1.2 i A' A hiG' hiG
      exact ⟨y, sameG ▸ hy, sameF ▸ hxy⟩
    · rintro ⟨y, hy, hxy⟩
      exact ⟨f, (rangeF f).mpr ⟨i, hiF⟩, A, (rangeG A).mpr ⟨i, hiG⟩, y, hy, hiF, hiG, hxy⟩
  have bound i C (hiJ : Rd_entry_d i C J) : M.mem C U := by
    have hi := (fn.bound_l hiJ).1
    obtain_dep ⟨f, _, hiF⟩ := representatives.2.1 i hi
    obtain_dep ⟨A, _, hiG⟩ := tests.2.1 i hi
    obtain_dep ⟨C', hC', pull⟩ := large i f A hiF hiG
    have same := Z.1.eq_of_same_members C' C (fun x => (pull x).trans (row i f A C hiF hiG hiJ x).symm)
    exact same ▸ hC'
  exact ⟨J, hJ, fn.retarget_l bound, row⟩

/-- 同一个原测度的原节点内短交。取 `μ = ω` 得内部可数测试的共同命中点。 -/
theoremₛ js_phalanx_measure_test_intersection_l
    {ω Λ K X R κ U μ F G : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (measure : Js_phalanx_normal_measure_d X κ U)
    (hμκ : M.mem μ κ) (hF : M.mem F X) (hG : M.mem G X)
    (representatives : Fn0_d μ X F) (tests : Fn0_d μ X G)
    (large : ∀ i f A, Rd_entry_d i f F → Rd_entry_d i A G →
      ∃ C, M.mem C U ∧ Pull_d κ f A C) :
    ∃ C x, M.mem C U ∧ M.mem x C ∧
      ∀ v, M.mem v C ↔ M.mem v κ ∧ ∀ i f A, M.mem i μ →
        Rd_entry_d i f F → Rd_entry_d i A G → ∃ y, M.mem y A ∧ Rd_entry_d v y f := by
  obtain_dep ⟨hκ, hU, measured⟩ := measure
  have hμ := source.transitive κ hκ μ hμκ
  obtain_dep ⟨J, hJ, fn, rows⟩ := js_phalanx_measure_pullback_sequence_l Z source hκ hμ hF hG
    representatives tests large
  let n : Nonempty {v // M.mem v X} := ⟨⟨κ, hκ⟩⟩
  let N := rt_model_l X n
  let m : N.Domain := ⟨μ, hμ⟩
  let u : N.Domain := ⟨U, hU⟩
  let j : N.Domain := ⟨J, hJ⟩
  obtain_dep ⟨C, hCU, inter⟩ := measured.complete m hμκ j ((rt_fn_l source.transitive n Z.1 m u j).mpr fn)
  obtain_dep ⟨x, hx⟩ := measured.ultra.2.1 C hCU
  refine ⟨C.val, x.val, hCU, hx, fun v => ⟨?_, ?_⟩⟩
  · intro hv
    let w : N.Domain := ⟨v, source.transitive C.val C.property v hv⟩
    obtain ⟨hvk, all⟩ := (inter w).mp hv
    refine ⟨hvk, fun i f A hi hiF hiG => ?_⟩
    obtain_dep ⟨D, hDU, hiJ⟩ := fn.2.1 i hi
    let i' : N.Domain := ⟨i, source.transitive μ hμ i hi⟩
    let d : N.Domain := ⟨D, source.transitive U hU D hDU⟩
    have edge := (rt_entry_l source.transitive n Z.1 i' d j).mpr hiJ
    exact ((rows i f A D hiF hiG hiJ v).mp (all i' hi d hDU edge)).2
  · rintro ⟨hvk, all⟩
    let w : N.Domain := ⟨v, source.transitive κ hκ v hvk⟩
    refine (inter w).mpr ⟨hvk, fun i hi D _ hiJ => ?_⟩
    obtain_dep ⟨f, _, hiF⟩ := representatives.2.1 i.val hi
    obtain_dep ⟨A, _, hiG⟩ := tests.2.1 i.val hi
    have edge := (rt_entry_l source.transitive n Z.1 i D j).mp hiJ
    exact (rows i.val f A D.val hiF hiG edge v).mpr ⟨hvk, all i.val f A hi hiF hiG⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
