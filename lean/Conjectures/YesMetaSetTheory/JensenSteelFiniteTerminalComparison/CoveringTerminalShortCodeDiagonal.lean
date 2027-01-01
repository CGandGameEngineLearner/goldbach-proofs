import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.Model.SetTheory.Source.Relation

/-! # 从原码的实际查询表到原根内的对角矛盾

查询表只存放原短扩张子码的下标。已返回的同一个码决定查询答案；
纤维收集在原根内把这些答案变成实际子集和一张序数枚举图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对每对序数查询表 `q` 给出的码位。只需要原根的有界分离和纤维收集。 -/
theoremₛ js_cover_short_query_enumeration_l
    {ω μ K X R P q C : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hPW : M.mem P X) (hqW : M.mem q X) (hCW : M.mem C X) :
    ∃ A f, M.mem A X ∧ M.mem f X ∧ Fn0_d μ A f ∧
      M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f μ A ∧
      ∀ i U, Rd_entry_d i U f → ∀ x, M.mem x U ↔
        M.mem x μ ∧ ∃ p, M.mem p P ∧ KPair_d M p i x ∧
          ∃ r, M.mem r C ∧ Rd_entry_d p r q := by
  obtain_dep ⟨_, model⟩ := root.code
  let φ : BinarySchema 3 := { code := closedₛ (Formula.existsMem (.bound 2)
    (Formula.existsMem (.bound 4) (.conj (kpair0_m (.bound 1) (.bound 3) (.bound 2))
      (rd_entry0_m (.bound 1) .newest (.bound 6))))) }
  let ρ : Env M 3 := ⟨Fin.cases P (Fin.cases C (fun _ => q)), fun _ => P⟩
  have sat i x : φ.denote ρ i x ↔ ∃ p, M.mem p P ∧ ∃ r, M.mem r C ∧
      KPair_d M p i x ∧ Rd_entry_d p r q := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨f, _, hfW, _, hfn, rows⟩ := sc_separation_function_l Z root.omega root.transitive
    model root.theory φ (by
      simp only [schema_read, φ]
      exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))
    ρ (Fin.cases hPW (Fin.cases hCW (fun _ => hqW))) root.cardinal_mem root.cardinal_mem
  obtain_dep ⟨A, hAW, range⟩ := sc_range_source_l Z root.omega root.transitive model root.theory hfW
  have fn : Fn0_d μ A f := hfn.retarget_l fun i U hiU => (range U).mpr ⟨i, hiU⟩
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) f μ A := by
    intro U hU
    obtain_dep ⟨i, hiU⟩ := (range U).mp hU
    exact ⟨i, (fn.bound_l hiU).1, hiU⟩
  refine ⟨A, f, hAW, hfW, fn, onto, fun i U hiU x => ?_⟩
  refine (rows i U hiU x).trans (and_congr_right fun _ => (sat i x).trans ?_)
  exact ⟨fun ⟨p, hp, r, hr, pair, hpr⟩ => ⟨p, hp, pair, r, hr, hpr⟩,
    fun ⟨p, hp, pair, r, hr, hpr⟩ => ⟨p, hp, r, hr, pair, hpr⟩⟩

/-- 完整的原查询表与原超幂的捕获给出对角矛盾。
    覆盖输入是原短超幂成员和查询完备性；源内枚举由上一个定理构造。 -/
theoremₛ js_cover_short_query_diagonal_l
    {ω μ K X R N P q C : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hPW : M.mem P X) (hqW : M.mem q X) (hCW : M.mem C X)
    (capture : ∀ U, M.mem U X → M.MemberSubset U μ → M.mem U N)
    (queries : ∀ U, M.mem U N → M.MemberSubset U μ →
      ∃ i, M.mem i μ ∧ ∀ x, M.mem x μ →
        (M.mem x U ↔ ∃ p, M.mem p P ∧ KPair_d M p i x ∧
          ∃ r, M.mem r C ∧ Rd_entry_d p r q)) : False := by
  obtain_dep ⟨A, f, hAW, hfW, fn, _, rows⟩ :=
    js_cover_short_query_enumeration_l Z root hPW hqW hCW
  obtain_dep ⟨_, model⟩ := root.code
  let φ : UnarySchema 2 := { code := closedₛ (Formula.existsMem (.bound 1)
    (.conj (rd_entry0_m (.bound 1) .newest (.bound 3)) (.neg (.mem (.bound 1) .newest)))) }
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => f), fun _ => f⟩
  have sat i : φ.denote ρ i ↔ ∃ U, M.mem U A ∧ Rd_entry_d i U f ∧ ¬ M.mem i U := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨D, hDW, diag⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega root.transitive model
    root.theory φ (by
      simp only [schema_read, φ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))))
    ρ (Fin.cases hAW (fun _ => hfW)) root.cardinal_mem
  have spec i : M.mem i D ↔ M.mem i μ ∧
      ∃ U, M.mem U A ∧ Rd_entry_d i U f ∧ ¬ M.mem i U :=
    (diag i).trans (and_congr_right fun _ => sat i)
  have sub : M.MemberSubset D μ := fun x hx => ((spec x).mp hx).1
  obtain_dep ⟨i, hi, read⟩ := queries D (capture D hDW sub) sub
  obtain_dep ⟨U, hU, hiU⟩ := fn.2.1 i hi
  have same : D = U := Z.1.eq_of_same_members D U fun x =>
    ⟨fun hx => (rows i U hiU x).mpr ⟨sub x hx, (read x (sub x hx)).mp hx⟩,
      fun hx => by
        obtain_dep ⟨hxμ, hit⟩ := (rows i U hiU x).mp hx
        exact (read x hxμ).mpr hit⟩
  subst U
  have deny : ¬ M.mem i D := by
    intro hiD
    obtain_dep ⟨_, U, _, hiU', absent⟩ := (spec i).mp hiD
    have eq := (fn0_function_l (ZF.modelsKP Z) fn).1.2 i U D hiU' hiU
    exact absent (eq.symm ▸ hiD)
  exact deny ((spec i).mpr ⟨hi, D, hU, hiU, deny⟩)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
