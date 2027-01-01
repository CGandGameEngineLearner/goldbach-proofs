import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverCountableCopiedRootSelectedTruth
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverCountableTestsTable
import Conjectures.YesMetaSetTheory.JensenSteelOriginalParameterFormulaTests.CoverCountableFormulaTestPool

/-! # §5.22 坏树查询的实际所选行与所选根值图

原查询/代表图自己的 `Number` 给出实际可数坐标。先在目标源中收集这些坐标
的值域，再统一化原查询图，得到同一坐标上的测度原子行。随后从每条原查询
读取实际代表行，并与一个共同候选配对为 `R × D` 中的真实行；`Selected`
由源内统一化构造，并在原坐标上读回查询、测度记录以及正负测试成员。
最后把这张实际选择表交给第 63 轮所选根值定理。整个构造不枚举 `D`。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Jbtsg_coordinate_row_d / jbtsg_coordinate_row_m
    (Pool Atoms Number raw k p) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ q ∈ Pool, rd_entry0_sat_l(q, k, Number) ∧ rd_entry0_sat_l(q, p, raw)⟫

private theoremₛ jbtsg_coordinate_row_delta_l {d}
    (Pool Atoms Number raw k p : Term d) :
    (jbtsg_coordinate_row_m Pool Atoms Number raw k p).IsDelta0 := by
  exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

/-- 用原查询/代表图的实际编号在源内收集坐标值域，并统一化原查询行。
读回保持同一个 `Number` 坐标，不另建枚举。 -/
theoremₛ js_cover_countable_bad_tree_coordinate_rows_l
    {ω κ Ksrc C' R' c' Pool Atoms Raw Number : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) Number Pool ω)
    (raw : Fn0_d Pool Atoms Raw)
    (hPool : M.mem Pool C') (hAtoms : M.mem Atoms C')
    (hNumber : M.mem Number C') (hRaw : M.mem Raw C') :
    ∃ Slots Rows, M.mem Slots C' ∧ M.mem Rows C' ∧
      M.MemberSubset Slots ω ∧ Fn0_d Slots Atoms Rows ∧
      ∀ k p, Rd_entry_d k p Rows ↔ M.mem k Slots ∧
        ∃ q, M.mem q Pool ∧ Rd_entry_d q k Number ∧ Rd_entry_d q p Raw := by
  classical
  obtain_dep ⟨Slots, hSlots, range⟩ :=
    sc_range_source_l Z target.omega target.transitive mc' target.theory hNumber
  have sub : M.MemberSubset Slots ω := by
    intro k hk
    obtain_dep ⟨q, hqk⟩ := (range k).mp hk
    exact number.1.output_mem_of_pairMember hqk
  let ρ : Env M 4 :=
    ⟨Fin.cases Raw (Fin.cases Number (Fin.cases Atoms (fun _ => Pool))),
      fun _ => Pool⟩
  let φ : BinarySchema 4 := {
    code := closedₛ jbtsg_coordinate_row_m (.bound 5) (.bound 4) (.bound 3)
      (.bound 2) (.bound 1) .newest }
  have read (k p : M.Domain) : φ.denote ρ k p ↔
      ∃ q, M.mem q Pool ∧ Rd_entry_d q k Number ∧ Rd_entry_d q p Raw := by
    simp only [φ, schema_eval, jbtsg_coordinate_row_sat_l Z.1]
    rfl
  have total : ∀ k, M.mem k Slots → ∃ p, M.mem p Atoms ∧ φ.denote ρ k p := by
    intro k hk
    obtain_dep ⟨q, hqk⟩ := (range k).mp hk
    have hq : M.mem q Pool := number.1.input_mem_of_pairMember hqk
    obtain_dep ⟨p, hp, hqp⟩ := raw.2.1 q hq
    exact ⟨p, hp, (read k p).mpr ⟨q, hq, hqk, hqp⟩⟩
  have unique : ∀ k p p', φ.denote ρ k p → φ.denote ρ k p' → p = p' := by
    intro k p p' hp hp'
    obtain_dep ⟨q, _, hqk, hqp⟩ := (read k p).mp hp
    obtain_dep ⟨q', _, hq'k, hq'p⟩ := (read k p').mp hp'
    have sameQ : q' = q := number.2 q' q k hq'k hqk
    subst q'
    exact (fn0_function_l (ZF.modelsKP Z) raw).1.2 q p p' hqp hq'p
  obtain_dep ⟨Rows, hRows, rows, spec⟩ :=
    sc_uniform_source_l Z target.omega target.transitive mc' target.theory φ
      (by simp only [schema_read, φ]; exact jbtsg_coordinate_row_delta_l ..)
      ρ (Fin.cases hRaw (Fin.cases hNumber (Fin.cases hAtoms (fun _ => hPool))))
      hSlots hAtoms total
  refine ⟨Slots, Rows, hSlots, hRows, sub, rows, ?_⟩
  intro k p
  constructor
  · intro hkp
    exact ⟨(rows.bound_l hkp).1, (read k p).mp (spec k p hkp)⟩
  · rintro ⟨hk, q, hq, hqk, hqp⟩
    obtain_dep ⟨p', _, hkp'⟩ := rows.2.1 k hk
    have sameP : p' = p := unique k p' p (spec k p' hkp') ((read k p).mpr ⟨q, hq, hqk, hqp⟩)
    subst p'
    exact hkp'

private set_predicate Jbtsg_selected_row_d / jbtsg_selected_row_m
    (Slots Pool Codes R Number W s w₀ i w) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪(i ∈ Slots ∧ ∃ q ∈ Pool, ∃ z ∈ Codes, ∃ r ∈ R,
      rd_entry0_sat_l(q, i, Number) ∧ kpair0_sat_l(q, z, r) ∧
        kpair0_sat_l(w, r, s)) ∨
    (i ∉ Slots ∧ w = w₀)⟫

private theoremₛ jbtsg_selected_row_delta_l {d}
    (Slots Pool Codes R Number W s w₀ i w : Term d) :
    (jbtsg_selected_row_m Slots Pool Codes R Number W s w₀ i w).IsDelta0 := by
  refine .disj ?_ ?_
  · refine .conj (.mem ..) ?_
    refine .existsMem _ (.existsMem _ (.existsMem _ ?_))
    exact .conj (rd_entry0_delta_l ..)
      (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))
  · exact .conj (.neg (.mem ..)) (.atom ..)

/-- 从原坏树查询/代表图构造实际 `Selected : Fn0_d ω W Selected`。

原坐标处选出的行是原查询所读实际代表行与共同候选的配对；坐标外只填一个
已有的实际行。正负测试成员和测度记录均沿原查询坐标读回。最后同一张
`Selected` 被送入统一复制根表，得到内部所选根对象图和所选根值图。 -/
theoremₛ js_cover_countable_bad_tree_selected_root_values_l (CM : M.Models ZFC)
    {ω κ Ksrc C' R' c' c V L X R D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u J N V₀ δ P' π K K' Atoms Raw A₀ B₀
      Codes W E Compat D₀ Pool Number Pos Neg
      : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (table : Js_countable_formula_environment_table_d
      Z ω V L X R D S C U A Len Params RowParams P PA PB PG Proj PJ f u)
    (hV : M.mem V C') (hL : M.mem L C') (hX : M.mem X C')
    (hR : M.mem R C') (hD : M.mem D C') (hS : M.mem S C')
    (hC : M.mem C C') (hU : M.mem U C') (hParams : M.mem Params C')
    (hP : M.mem P C') (hProj : M.mem Proj C') (hA : M.mem A C')
    (hLen : M.mem Len C') (hRowParams : M.mem RowParams C')
    (hPA : M.mem PA C') (hPB : M.mem PB C') (hPG : M.mem PG C')
    (hPJ : M.mem PJ C') (hf : M.mem f C') (hJ : M.mem J C')
    (rootGraph : Fn0_d X V J)
    (pool : Js_countable_formula_test_pool_d
      Z ω c X R D W E Compat D₀ Codes Pool Number Pos Neg)
    (hW : M.mem W C') (hCodes : M.mem Codes C') (hPool : M.mem Pool C')
    (hNumber : M.mem Number C')
    (raw : Fn0_d Pool Atoms Raw) (hAtoms : M.mem Atoms C') (hRaw : M.mem Raw C')
    (querySeed : ∃ q, M.mem q Pool) (candidateSeed : ∃ s, M.mem s D)
    (tN : M.TransitiveSet N) (tV : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N P V P' π) (rud : Rd_closed_d N)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) δ V₀) (limit : M.IsLimitOrdinal δ) (power : M.IsPowerSetOf V V₀)
    (ωL : M.MemberSubset ω L) (low : M.MemberSubset L V₀) (upper : M.MemberSubset L K')
    (fixedω : Rd_entry_d ω ω π) (fixed : ∀ i, M.mem i ω → Rd_entry_d i i π)
    (imageK : Rd_entry_d K K' π)
    (spaces : ∀ n, M.mem n ω → ∃ D, M.mem D N ∧ Ep_space_d K n D)
    (atoms : ∀ p, M.mem p Atoms → ∃ v, Rt_tuple_d v p ∧ Js_countable_measure_atom_d ω L π v)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (baseA : Fn0_d ω S A₀) (baseB : Fn0_d ω C B₀)
    (baseHits : ∀ i a T, Rd_entry_d i a A₀ → Rd_entry_d i T B₀ →
      ∃ T', Rd_entry_d T T' π ∧ M.mem a T') :
    ∃ Slots Rows TestA TestB TestPool Saved Selected SelectedRoots RootValues,
      M.mem Slots C' ∧ M.mem Rows C' ∧ M.mem Selected C' ∧
      M.mem SelectedRoots C' ∧ M.mem RootValues C' ∧
      M.MemberSubset Slots ω ∧ Fn0_d Slots Atoms Rows ∧
      (∀ k p, Rd_entry_d k p Rows ↔ M.mem k Slots ∧
        ∃ q, M.mem q Pool ∧ Rd_entry_d q k Number ∧ Rd_entry_d q p Raw) ∧
      Js_countable_test_tables_d ω N L K K' π Slots Rows S A₀ B₀
        TestA TestB TestPool Saved ∧
      Fn0_d ω W Selected ∧
      (∀ i w, M.mem i Slots → Rd_entry_d i w Selected →
        ∃ q p Wrow z r s f a Tpos Tneg v wit,
          M.mem q Pool ∧ Rd_entry_d q i Number ∧ Rd_entry_d i p Rows ∧
          Rd_entry_d q p Raw ∧ Rd_entry_d i Wrow Saved ∧
          M.mem z Codes ∧ M.mem r R ∧ M.mem s D ∧
          KPair_d M q z r ∧ KPair_d M w r s ∧
          M.mem f E ∧ Jcf_candidate_env_d W Compat r s f ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z ∧
          Rd_entry_d q Tpos Pos ∧ Rd_entry_d q Tneg Neg ∧
          (M.mem s Tpos ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f) ∧
          (M.mem s Tneg ↔ ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f) ∧
          Rt_tuple_d v p ∧ Rt_tuple_d wit Wrow ∧
          Js_countable_measure_record_d ω L K K' π v wit ∧
          Rd_entry_d i (wit 1) TestA ∧ Rd_entry_d i (wit 6) TestB) ∧
      Fn0_d ω X SelectedRoots ∧ Fn0_d ω V RootValues ∧
      (∀ i x, Rd_entry_d i x SelectedRoots ↔ M.mem i ω ∧
        ∃ w, M.mem w W ∧ Rd_entry_d i w Selected ∧
          ∃ r s, M.mem r R ∧ M.mem s D ∧ KPair_d M w r s ∧
            Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
              A Len RowParams PA PB PG PJ u r i x) ∧
      (∀ i x, Rd_entry_d i x RootValues ↔
        ∃ r, M.mem r X ∧ Rd_entry_d i r SelectedRoots ∧ Rd_entry_d r x J) := by
  classical
  obtain_dep ⟨Slots, Rows, hSlots, hRows, sub, rows, rowRead⟩ :=
    js_cover_countable_bad_tree_coordinate_rows_l Z target mc' pool.number raw
      hPool hAtoms hNumber hRaw
  obtain_dep ⟨TestA, TestB, TestPool, Saved, testTable⟩ :=
    js_cover_countable_tests_table_l Z CM target.omega tN tV emb rud rank limit power
      ωL low upper fixedω fixed imageK spaces atoms sub rows supports baseA baseB baseHits
  obtain_dep ⟨q₀, hq₀⟩ := querySeed
  obtain_dep ⟨s₀, hs₀⟩ := candidateSeed
  obtain_dep ⟨z₀, hz₀, r₀, hr₀, hq₀z₀r₀⟩ := (pool.product q₀).mp hq₀
  obtain_dep ⟨w₀, hw₀r₀⟩ := (kp_pair_l (ZF.modelsKP Z)).total r₀ s₀
  have hw₀ : M.mem w₀ W :=
    (pool.candidate_product w₀).mpr ⟨r₀, hr₀, s₀, hs₀, hw₀r₀⟩
  have hs₀C' : M.mem s₀ C' := target.transitive D hD s₀ hs₀
  have hw₀C' : M.mem w₀ C' := target.transitive W hW w₀ hw₀
  let ρ : Env M 8 :=
    ⟨Fin.cases w₀ (Fin.cases s₀ (Fin.cases W (Fin.cases Number (Fin.cases R
      (Fin.cases Codes (Fin.cases Pool (fun _ => Slots))))))), fun _ => Pool⟩
  let φ : BinarySchema 8 := {
    code := closedₛ jbtsg_selected_row_m (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read (i w : M.Domain) : φ.denote ρ i w ↔
      Jbtsg_selected_row_d Slots Pool Codes R Number W s₀ w₀ i w := by
    simp only [φ, schema_eval, jbtsg_selected_row_sat_l Z.1]
    rfl
  have total : ∀ i, M.mem i ω → ∃ w, M.mem w W ∧ φ.denote ρ i w := by
    intro i hi
    by_cases hsi : M.mem i Slots
    · obtain_dep ⟨p, _, hip⟩ := rows.2.1 i hsi
      obtain_dep ⟨q, hq, hqi, _⟩ := ((rowRead i p).mp hip).2
      obtain_dep ⟨z, hz, r, hr, hqzr⟩ := (pool.product q).mp hq
      obtain_dep ⟨w, hwr⟩ := (kp_pair_l (ZF.modelsKP Z)).total r s₀
      have hw : M.mem w W := (pool.candidate_product w).mpr ⟨r, hr, s₀, hs₀, hwr⟩
      exact ⟨w, hw, (read i w).mpr (Or.inl ⟨hsi, q, hq, z, hz, r, hr, hqi, hqzr, hwr⟩)⟩
    · exact ⟨w₀, hw₀, (read i w₀).mpr (Or.inr ⟨hsi, fun _ => Iff.rfl⟩)⟩
  obtain_dep ⟨Selected, hSelected, selectedRows, spec⟩ :=
    sc_uniform_source_l Z target.omega target.transitive mc' target.theory φ
      (by simp only [schema_read, φ]; exact jbtsg_selected_row_delta_l ..)
      ρ (Fin.cases hw₀C' (Fin.cases hs₀C' (Fin.cases hW (Fin.cases hNumber
        (Fin.cases hR (Fin.cases hCodes (Fin.cases hPool (fun _ => hSlots))))))))
      target.omega_mem hW total
  have selectedReadback : ∀ i w, M.mem i Slots → Rd_entry_d i w Selected →
      ∃ q p Wrow z r s f a Tpos Tneg v wit,
        M.mem q Pool ∧ Rd_entry_d q i Number ∧ Rd_entry_d i p Rows ∧
        Rd_entry_d q p Raw ∧ Rd_entry_d i Wrow Saved ∧
        M.mem z Codes ∧ M.mem r R ∧ M.mem s D ∧
        KPair_d M q z r ∧ KPair_d M w r s ∧
        M.mem f E ∧ Jcf_candidate_env_d W Compat r s f ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z ∧
        Rd_entry_d q Tpos Pos ∧ Rd_entry_d q Tneg Neg ∧
        (M.mem s Tpos ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f) ∧
        (M.mem s Tneg ↔ ¬ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f) ∧
        Rt_tuple_d v p ∧ Rt_tuple_d wit Wrow ∧
        Js_countable_measure_record_d ω L K K' π v wit ∧
        Rd_entry_d i (wit 1) TestA ∧ Rd_entry_d i (wit 6) TestB := by
    intro i w hi hiw
    rcases (read i w).mp (spec i w hiw) with
      ⟨hsi, q, hq, z, hz, r, hr, hqi, hqzr, hwr⟩ | ⟨hsi, _⟩
    · obtain_dep ⟨p, hp, hip⟩ := rows.2.1 i hi
      obtain_dep ⟨q', _, hq'i, hqp⟩ := ((rowRead i p).mp hip).2
      have sameQ : q' = q := pool.number.2 q' q i hq'i hqi
      subst q'
      obtain_dep ⟨z', r', f, a, Tpos, Tneg, hz', hr', hf, hpair, henv, hcode, _,
        hpos, hneg, _, _, hposSat, hnegSat, _, _⟩ :=
        js_countable_formula_test_pool_candidate_l Z pool target.omega hq hs₀
      obtain_dep ⟨sameCode, sameRow⟩ := kpair_injective_l M hpair hqzr
      subst z' r'
      obtain_dep ⟨Wrow, _, hiWrow⟩ := testTable.records.2.1 i hi
      obtain_dep ⟨v, vpack, _⟩ := atoms p ((raw.bound_l hqp).2)
      obtain_dep ⟨wit, witpack, layout, hitA, hitB⟩ :=
        testTable.row i p Wrow hip hiWrow v vpack
      exact ⟨q, p, Wrow, z, r, s₀, f, a, Tpos, Tneg, v, wit,
        hq, hqi, hip, hqp, hiWrow, hz, hr, hs₀, hqzr, hwr, hf, henv, hcode,
        hpos, hneg, hposSat, hnegSat, vpack, witpack, layout, hitA, hitB⟩
    · exact (hsi hi).elim
  obtain_dep ⟨Wcopy, WI, Roots, hWcopy, hWI, hRoots, product, productWI, roots, rootsRead⟩ :=
    js_countable_copied_root_table_l Z target mc' table hV hL hX hR hD hS hC hU
      hParams hP hProj hA hLen hRowParams hPA hPB hPG hPJ hf
  have sameW : Wcopy = W := Z.1.eq_of_same_members Wcopy W fun w =>
    (product w).trans (pool.candidate_product w).symm
  subst Wcopy
  obtain_dep ⟨SelectedRoots, RootValues, hSelectedRoots, hRootValues,
    selectedRoots, rootValues, selectedRootRead, rootValueRead⟩ :=
    js_countable_copied_root_selected_values_l Z target mc' hX hW hWI hRoots hJ hV
      hSelected product productWI roots rootsRead rootGraph selectedRows
  exact ⟨Slots, Rows, TestA, TestB, TestPool, Saved, Selected, SelectedRoots, RootValues,
    hSlots, hRows, hSelected, hSelectedRoots, hRootValues, sub, rows, rowRead, testTable,
    selectedRows, selectedReadback, selectedRoots, rootValues, selectedRootRead, rootValueRead⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
