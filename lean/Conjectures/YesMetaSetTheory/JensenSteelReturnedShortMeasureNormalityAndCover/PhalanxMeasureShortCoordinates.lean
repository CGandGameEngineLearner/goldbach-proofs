import Conjectures.YesMetaSetTheory.JensenSteelReturnedMeasureTestsAndCover.PhalanxMeasureTestIntersection
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceProjection

/-! # 回返正规测度的有限支撑图

用 `κ + 1` 中的有限函数编号单生成元扩张子的分量。在测度坐标 `x < κ`
处，把支撑的每个 `κ` 坐标改成 `x`，逐点保留所有低于 `κ` 的坐标。
以下构造产生原节点内部的实际函数，而不是只给出外部的坐标赋值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 同一个测度坐标替换全部等于 `κ` 的种子坐标。 -/
set_predicate Js_measure_patch_d / js_measure_patch_m (κ L n a x t) in M :=
  ⟪∀ i ∈ n, ∀ y ∈ L, rd_entry0_sat_l(i, y, a) →
    (esp_eq(y, κ) ∧ rd_entry0_sat_l(i, x, t)) ∨ (y ∈ κ ∧ rd_entry0_sat_l(i, y, t))⟫

theoremₛ js_measure_patch_delta_l {d} (κ L n a x t : Term d) :
    (js_measure_patch_m κ L n a x t).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.disj (.conj (.atom ..) (rd_entry0_delta_l ..)) (.conj (.mem ..) (rd_entry0_delta_l ..)))))

include Z in
/-- 一个支撑在给定测度坐标上只给出一条替换图。 -/
theoremₛ js_measure_patch_unique_l {κ L n a x s t : M.Domain}
    (support : Fn0_d n L a) (fs : Fn0_d n κ s) (ft : Fn0_d n κ t)
    (hs : Js_measure_patch_d κ L n a x s) (ht : Js_measure_patch_d κ L n a x t) : s = t := by
  apply fs.ext_l Z.1 ft
  intro i hi
  obtain_dep ⟨y, hy, edge⟩ := support.2.1 i hi
  by_cases e : y = κ
  · have value {v : M.Domain} (h : Js_measure_patch_d κ L n a x v) : Rd_entry_d i x v := by
      rcases h i hi y hy edge with hκ | low
      · exact hκ.2
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (e ▸ low.1)).elim
    exact ⟨x, value hs, value ht⟩
  · have value {v : M.Domain} (h : Js_measure_patch_d κ L n a x v) : Rd_entry_d i y v := by
      rcases h i hi y hy edge with hκ | low
      · exact (e hκ.1).elim
      · exact low.2
    exact ⟨y, value hs, value ht⟩

/-- 原支撑图的替换也适用于 `ω` 长的共同支撑。 -/
theoremₛ js_measure_patch_source_l {ω Λ K X R κ L n a x : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (hκ : M.mem κ X)
    (hn : M.mem n X) (ha : M.mem a X) (succ : M.SuccessorOf L κ)
    (support : Fn0_d n L a) (hx : M.mem x κ) :
    ∃ t, M.mem t X ∧ Fn0_d n κ t ∧ Js_measure_patch_d κ L n a x t := by
  obtain_dep ⟨c, model⟩ := source.code
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases a (fun _ => x)), fun _ => x⟩
  let φ : BinarySchema 3 := {
    code := closedₛ .disj
      (.conj (rd_entry0_m (.bound 1) (.bound 2) (.bound 3)) (Formula.extensionalEq .newest (.bound 4)))
      (rd_entry0_m (.bound 1) .newest (.bound 3)) }
  have sat i y : φ.denote ρ i y ↔ (Rd_entry_d i κ a ∧ y = x) ∨ Rd_entry_d i y a := by
    simp only [φ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨t, ht, fn, read⟩ := sc_uniform_source_l Z source.omega source.transitive model source.theory φ
    (by
      simp only [schema_read, φ]
      exact .disj (.conj (rd_entry0_delta_l ..) (.atom ..)) (rd_entry0_delta_l ..))
    ρ (Fin.cases hκ (Fin.cases ha (fun _ => source.transitive κ hκ x hx))) hn hκ (fun i hi => by
      obtain_dep ⟨y, hy, edge⟩ := support.2.1 i hi
      rcases (succ y).mp hy with low | atκ
      · exact ⟨y, low, (sat i y).mpr (Or.inr edge)⟩
      · have eq := Z.1.eq_of_same_members y κ atκ
        exact ⟨x, hx, (sat i x).mpr (Or.inl ⟨eq ▸ edge, rfl⟩)⟩)
  have sf := fn0_function_l (ZF.modelsKP Z) support
  refine ⟨t, ht, fn, fun i hi y _ edge => ?_⟩
  obtain_dep ⟨z, hz, iz⟩ := fn.2.1 i hi
  rcases (sat i z).mp (read i z iz) with ⟨ik, eq⟩ | ia
  · exact Or.inl ⟨sf.1.2 i y κ edge ik, eq ▸ iz⟩
  · have eq := sf.1.2 i y z edge ia
    exact Or.inr ⟨eq.symm ▸ hz, eq.symm ▸ iz⟩

include Z in
/-- 使用同一测度坐标时，较短支撑给出的值是原较长支撑值的限制。 -/
theoremₛ js_measure_patch_prefix_l {κ L n m a b x s t : M.Domain}
    (an : Fn0_d n L a) (st : Fn0_d n κ s)
    (sub : M.MemberSubset a b) (indices : M.MemberSubset n m)
    (hs : Js_measure_patch_d κ L n a x s) (ht : Js_measure_patch_d κ L m b x t) :
    M.MemberSubset s t := by
  intro p hp
  obtain_dep ⟨i, hi, y, _, pair⟩ := st.1 p hp
  obtain_dep ⟨z, hz, ia⟩ := an.2.1 i hi
  have ib : Rd_entry_d i z b := ia.elim fun q hq => ⟨q, hq.1, sub q hq.2⟩
  have consistent : ∃ v, Rd_entry_d i v s ∧ Rd_entry_d i v t := by
    by_cases e : z = κ
    · rcases hs i hi z hz ia with sx | low
      · rcases ht i (indices i hi) z hz ib with tx | low
        · exact ⟨x, sx.2, tx.2⟩
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (e ▸ low.1)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (e ▸ low.1)).elim
    · rcases hs i hi z hz ia with sx | slow
      · exact (e sx.1).elim
      · rcases ht i (indices i hi) z hz ib with tx | tlow
        · exact (e tx.1).elim
        · exact ⟨z, slow.2, tlow.2⟩
  obtain_dep ⟨v, ivs, ivt⟩ := consistent
  have eq := (fn0_function_l (ZF.modelsKP Z) st).1.2 i v y ivs ⟨p, pair, hp⟩
  obtain_dep ⟨q, qp, qt⟩ := (eq ▸ ivt : Rd_entry_d i y t)
  exact kpair_unique_l M Z.1 qp pair ▸ qt

/-- 从原支撑构造源内的投影 `κ → κⁿ`，读回每条实际图边。 -/
theoremₛ js_measure_short_coordinates_l {ω Λ K X R κ L n a D : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω Λ K X R) (hκ : M.mem κ X) (hL : M.mem L X)
    (succ : M.SuccessorOf L κ) (hn : M.mem n ω) (ha : M.mem a X)
    (support : Fn0_d n L a) (hD : M.mem D X) (space : Ep_space_d κ n D) :
    ∃ f, M.mem f X ∧ Fn0_d κ D f ∧
      ∀ x t, Rd_entry_d x t f ↔ M.mem x κ ∧ Fn0_d n κ t ∧ Js_measure_patch_d κ L n a x t := by
  obtain_dep ⟨c, model⟩ := source.code
  let ρ : Env M 4 := ⟨Fin.cases n (Fin.cases L (Fin.cases κ (fun _ => a))), fun _ => a⟩
  let φ : BinarySchema 4 := {
    code := closedₛ js_measure_patch_m (.bound 4) (.bound 3) (.bound 2) (.bound 5) (.bound 1) .newest }
  have sat x t : φ.denote ρ x t ↔ Js_measure_patch_d κ L n a x t := by
    simp only [φ, schema_eval]
    exact js_measure_patch_sat_l Z.1 ..
  obtain_dep ⟨f, hf, fn, select⟩ := sc_uniform_source_l Z source.omega source.transitive model source.theory φ
    (by simp only [schema_read, φ]; exact js_measure_patch_delta_l ..) ρ
    (Fin.cases (source.transitive ω source.omega_mem n hn) (Fin.cases hL (Fin.cases hκ (fun _ => ha))))
    hκ hD (fun x hx => by
      obtain_dep ⟨t, _, ht, patch⟩ := js_measure_patch_source_l Z source hκ
        (source.transitive ω source.omega_mem n hn) ha succ support hx
      exact ⟨t, (space t).mpr ht, (sat x t).mpr patch⟩)
  refine ⟨f, hf, fn, fun x t => ⟨fun h => ⟨(fn.bound_l h).1, (space t).mp (fn.bound_l h).2,
    (sat x t).mp (select x t h)⟩, ?_⟩⟩
  rintro ⟨hx, ht, patch⟩
  obtain_dep ⟨s, hs, edge⟩ := fn.2.1 x hx
  have e := js_measure_patch_unique_l Z support ((space s).mp hs) ht ((sat x s).mp (select x s edge)) patch
  exact e ▸ edge

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
