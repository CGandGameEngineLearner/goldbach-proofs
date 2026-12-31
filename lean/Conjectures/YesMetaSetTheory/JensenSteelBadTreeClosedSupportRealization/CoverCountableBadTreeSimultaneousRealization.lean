import Conjectures.YesMetaSetTheory.JensenSteelBadTreeClosedSupportRealization.CoverCountableBadTreeSelectedRootGraph
import YesMetaZFC.SetTheory.Filter.Countable
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # §5.22 坏树实际行的共同实现与重新选根

沿坏树的实际查询坐标，以目标真值表决定每一行采用原正测试还是原负测试。
原正负测试在候选域中互补，选中的一侧须由局部测度证书给出大性。将
这些真实测试沿坐标单射拉回到 ω，用内部可数完备性取得一个共同候选，再在
原坐标上用该候选重新生成复制根值图。该论证保留局部测度和目标真值的接口。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从实际坏树坐标读取原查询、正测试与负测试。 -/
theoremₛ js_cover_countable_bad_tree_query_rows_l
    {ω c X R D W E Compat D₀ Codes Pool Number Pos Neg
      Slots Rows Atoms Raw : M.Domain}
    (pool : Js_countable_formula_test_pool_d
      Z ω c X R D W E Compat D₀ Codes Pool Number Pos Neg)
    (rows : Fn0_d Slots Atoms Rows)
    (rowRead : ∀ k p, Rd_entry_d k p Rows ↔ M.mem k Slots ∧
      ∃ q, M.mem q Pool ∧ Rd_entry_d q k Number ∧ Rd_entry_d q p Raw) :
    ∃ Queries PosRows NegRows,
      Fn0_d Slots Pool Queries ∧ Fn0_d Slots D₀ PosRows ∧
      Fn0_d Slots D₀ NegRows ∧
      (∀ i q, Rd_entry_d i q Queries ↔ M.mem i Slots ∧
        ∃ p, Rd_entry_d i p Rows ∧ Rd_entry_d q i Number ∧ Rd_entry_d q p Raw) ∧
      (∀ i T, Rd_entry_d i T PosRows ↔
        ∃ q, Rd_entry_d i q Queries ∧ Rd_entry_d q T Pos) ∧
      (∀ i T, Rd_entry_d i T NegRows ↔
        ∃ q, Rd_entry_d i q Queries ∧ Rd_entry_d q T Neg) := by
  classical
  obtainₛ Queries, queryFn, queryRead :=
    ⟪i ∈ Slots ↦ q ∈ Pool |
      ∃ p, Rd_entry_d(i, p, Rows) ∧ Rd_entry_d(q, i, Number) ∧ Rd_entry_d(q, p, Raw)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨p, _, hip⟩ := rows.2.1 i hi
    obtain_dep ⟨q, hq, hqi, hqp⟩ := ((rowRead i p).mp hip).2
    exact ⟨q, p, hip, hqi, hqp⟩
  case unique =>
    intro i _ q q' hq hq'
    obtain_dep ⟨p, hip, hqi, hqp⟩ := hq
    obtain_dep ⟨p', hip', hq'i, hq'p⟩ := hq'
    have sameP := (fn0_function_l (ZF.modelsKP Z) rows).1.2 i p' p hip' hip
    subst p'
    exact pool.number.2 q q' i hqi hq'i
  case bound =>
    intro i q _ hq
    obtain_dep ⟨_, _, hqi, _⟩ := hq
    exact pool.number.1.input_mem_of_pairMember hqi
  have queries : Fn0_d Slots Pool Queries := fn0_of_function_l (ZF.modelsKP Z) queryFn
  have queryRead' i q : Rd_entry_d i q Queries ↔ M.mem i Slots ∧
      ∃ p, Rd_entry_d i p Rows ∧ Rd_entry_d q i Number ∧ Rd_entry_d q p Raw := by
    exact queryRead i q
  obtain_dep ⟨PosRows, posComp⟩ := cp0_exists_l (ZF.modelsKP Z) queries pool.positive
  obtain_dep ⟨NegRows, negComp⟩ := cp0_exists_l (ZF.modelsKP Z) queries pool.negative
  have posRows : Fn0_d Slots D₀ PosRows := posComp.1
  have negRows : Fn0_d Slots D₀ NegRows := negComp.1
  have posRead i T : Rd_entry_d i T PosRows ↔
      ∃ q, Rd_entry_d i q Queries ∧ Rd_entry_d q T Pos := by
    exact posComp.entry_l queries pool.positive
  have negRead i T : Rd_entry_d i T NegRows ↔
      ∃ q, Rd_entry_d i q Queries ∧ Rd_entry_d q T Neg := by
    exact negComp.entry_l queries pool.negative
  exact ⟨Queries, PosRows, NegRows, queries, posRows, negRows,
    queryRead', posRead, negRead⟩

/-- 每条实际查询的正负测试，在原候选域内逐点互补。 -/
theoremₛ js_cover_countable_formula_negative_iff_l
    {ω c X R D W E Compat D₀ Codes Pool Number Pos Neg q Tpos Tneg s : M.Domain}
    (pool : Js_countable_formula_test_pool_d
      Z ω c X R D W E Compat D₀ Codes Pool Number Pos Neg)
    (hpos : Rd_entry_d q Tpos Pos) (hneg : Rd_entry_d q Tneg Neg)
    (hs : M.mem s D) : M.mem s Tneg ↔ ¬ M.mem s Tpos := by
  have hq := ((pool.positive_read q Tpos).mp hpos).1
  obtain_dep ⟨z, r, pairPos, readPos⟩ := ((pool.positive_read q Tpos).mp hpos).2
  obtain_dep ⟨z', r', pairNeg, readNeg⟩ := ((pool.negative_read q Tneg).mp hneg).2
  have ⟨sameCode, sameRow⟩ := kpair_injective_l M pairNeg pairPos
  subst z' r'
  constructor
  · intro hsn hsp
    obtain_dep ⟨_, f, env, sat⟩ := (readPos s).mp hsp
    obtain_dep ⟨_, g, env', notSat⟩ := (readNeg s).mp hsn
    have same := jcf_candidate_env_unique_l Z pool.compatible env' env
    subst g
    exact notSat sat
  · intro notPos
    obtain_dep ⟨z', _, r', hr', pair⟩ := (pool.product q).mp hq
    have same := (kpair_injective_l M pair pairPos).2
    subst r'
    obtain_dep ⟨f, _, env⟩ :=
      jcf_candidate_env_exists_l Z pool.candidate_product pool.compatible hr' hs
    exact (readNeg s).mpr ⟨hs, f, env, fun sat => notPos ((readPos s).mpr ⟨hs, f, env, sat⟩)⟩

include Z in
/-- 逐原查询选取与目标真值一致的测度大测试。 -/
theoremₛ js_cover_countable_bad_tree_signed_rows_l
    {Slots D₀ PosRows NegRows Truth Measure : M.Domain}
    (posRows : Fn0_d Slots D₀ PosRows) (negRows : Fn0_d Slots D₀ NegRows)
    (largePos : ∀ i T, M.mem i Truth → Rd_entry_d i T PosRows → M.mem T Measure)
    (largeNeg : ∀ i T, ¬ M.mem i Truth → Rd_entry_d i T NegRows → M.mem T Measure) :
    ∃ Chosen, Fn0_d Slots Measure Chosen ∧
      ∀ i T, Rd_entry_d i T Chosen ↔ M.mem i Slots ∧
        ((M.mem i Truth ∧ Rd_entry_d i T PosRows) ∨
          (¬ M.mem i Truth ∧ Rd_entry_d i T NegRows)) := by
  classical
  obtainₛ Chosen, graph, read := ⟪i ∈ Slots ↦ T ∈ Measure |
    (i ∈ Truth ∧ Rd_entry_d(i, T, PosRows)) ∨
      (i ∉ Truth ∧ Rd_entry_d(i, T, NegRows))⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    by_cases hit : M.mem i Truth
    · obtain_dep ⟨T, _, edge⟩ := posRows.2.1 i hi
      exact ⟨T, Or.inl ⟨hit, edge⟩⟩
    · obtain_dep ⟨T, _, edge⟩ := negRows.2.1 i hi
      exact ⟨T, Or.inr ⟨hit, edge⟩⟩
  case unique =>
    intro i _ T V hT hV
    rcases hT with ⟨truth, edge⟩ | ⟨falsehood, edge⟩ <;>
      rcases hV with ⟨truth', edge'⟩ | ⟨falsehood', edge'⟩
    · exact (fn0_function_l (ZF.modelsKP Z) posRows).1.2 i T V edge edge'
    · exact (falsehood' truth).elim
    · exact (falsehood truth').elim
    · exact (fn0_function_l (ZF.modelsKP Z) negRows).1.2 i T V edge edge'
  case bound =>
    intro i T _ hT
    exact hT.elim (fun h => largePos i T h.1 h.2) (fun h => largeNeg i T h.1 h.2)
  exact ⟨Chosen, fn0_of_function_l (ZF.modelsKP Z) graph, read⟩

include Z in
/-- 沿实际坐标序列拉回已选测试，并一次应用内部可数完备性。 -/
theoremₛ js_cover_countable_bad_tree_common_candidate_l
    {ω D Measure Slots Chosen fallback : M.Domain}
    (sub : M.MemberSubset Slots ω)
    (chosen : Fn0_d Slots Measure Chosen)
    (cc : FilterZF.Cc_d ω D Measure)
    (hfallback : M.mem fallback D) :
    ∃ s, M.mem s D ∧ ∀ i T, Rd_entry_d i T Chosen → M.mem s T := by
  classical
  by_cases inhabited : ∃ i, M.mem i Slots
  · obtain_dep ⟨i₀, hi₀⟩ := inhabited
    obtainₛ inc, inj := ⟪Slots ↪ ω⟫ using (kp_pair_l (ZF.modelsKP Z)) via sub
    obtain_dep ⟨retract, retractFn, retractRead⟩ :=
      ZF.injection_retract_l (kp_pair_l (ZF.modelsKP Z)) Z inj (fun _ hx => hx) hi₀
    have retractF := fn0_of_function_l (ZF.modelsKP Z) retractFn
    obtain_dep ⟨F, composition⟩ := cp0_exists_l (ZF.modelsKP Z) retractF chosen
    have fF := composition.1
    obtain_dep ⟨s, hsD, meet⟩ := cc F fF
    refine ⟨s, hsD, ?_⟩
    intro i T hiT
    obtain_dep ⟨n, hn, hin⟩ := inj.1.2.2 i (chosen.bound_l hiT).1
    exact meet n T hn ((composition.value_l retractF chosen (retractRead i n hin)).mpr hiT)
  · exact ⟨fallback, hfallback, fun i T hiT => (inhabited ⟨i, (chosen.bound_l hiT).1⟩).elim⟩

private set_predicate Jbtsg_reseed_row_d / jbtsg_reseed_row_m
    (Slots Pool Codes R Number W s w₀ i w) in M using (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪(i ∈ Slots ∧ ∃ q ∈ Pool, ∃ z ∈ Codes, ∃ r ∈ R,
      rd_entry0_sat_l(q, i, Number) ∧ kpair0_sat_l(q, z, r) ∧
        kpair0_sat_l(w, r, s)) ∨
    (i ∉ Slots ∧ w = w₀)⟫

private theoremₛ jbtsg_reseed_row_delta_l {d}
    (Slots Pool Codes R Number W s w₀ i w : Term d) :
    (jbtsg_reseed_row_m Slots Pool Codes R Number W s w₀ i w).IsDelta0 := by
  refine .disj ?_ ?_
  · refine .conj (.mem ..) ?_
    refine .existsMem _ (.existsMem _ (.existsMem _ ?_))
    exact .conj (rd_entry0_delta_l ..)
      (.conj (kpair0_delta_l ..) (kpair0_delta_l ..))
  · exact .conj (.neg (.mem ..)) (.atom ..)

/-- 用已经证明的共同候选替换任意 `candidateSeed`，在同一张实际坐标表上
    重新构造所选行、所选根对象以及所选根值。 -/
theoremₛ js_cover_countable_bad_tree_reseed_root_values_l
    {ω κ Ksrc C' R' c' c V L X R D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u J N π K K' Atoms Raw A₀ B₀
      Codes W E Compat D₀ Pool Number Pos Neg Slots Rows TestA TestB TestPool Saved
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
    (raw : Fn0_d Pool Atoms Raw)
    (hSlots : M.mem Slots C') (hRows : M.mem Rows C')
    (hTestA : M.mem TestA C') (hTestB : M.mem TestB C')
    (hTestPool : M.mem TestPool C') (hSaved : M.mem Saved C')
    (sub : M.MemberSubset Slots ω)
    (rows : Fn0_d Slots Atoms Rows)
    (rowRead : ∀ k p, Rd_entry_d k p Rows ↔ M.mem k Slots ∧
      ∃ q, M.mem q Pool ∧ Rd_entry_d q k Number ∧ Rd_entry_d q p Raw)
    (testTable : Js_countable_test_tables_d ω N L K K' π Slots Rows S A₀ B₀
      TestA TestB TestPool Saved)
    (s : M.Domain) (hs : M.mem s D)
    (wDefault : M.Domain) (hwDefault : M.mem wDefault W)
    (atoms : ∀ p, M.mem p Atoms → ∃ v, Rt_tuple_d v p ∧
      Js_countable_measure_atom_d ω L π v) :
    ∃ Selected SelectedRoots RootValues,
      M.mem Selected C' ∧ M.mem SelectedRoots C' ∧ M.mem RootValues C' ∧
      Fn0_d ω W Selected ∧
      (∀ i w, M.mem i Slots → Rd_entry_d i w Selected →
        ∃ q p Wrow z r f a Tpos Tneg v wit,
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
          ∃ r s', M.mem r R ∧ M.mem s' D ∧ KPair_d M w r s' ∧
            Jcrp_copied_root_choice_d ω V L X f s' D S C U Params P Proj
              A Len RowParams PA PB PG PJ u r i x) ∧
      (∀ i x, M.mem i Slots → (Rd_entry_d i x SelectedRoots ↔
        ∃ w r, M.mem w W ∧ Rd_entry_d i w Selected ∧ M.mem r R ∧
          KPair_d M w r s ∧
          Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
            A Len RowParams PA PB PG PJ u r i x)) ∧
      (∀ i x, Rd_entry_d i x RootValues ↔
        ∃ r, M.mem r X ∧ Rd_entry_d i r SelectedRoots ∧ Rd_entry_d r x J) := by
  classical
  have hsC' : M.mem s C' := target.transitive D hD s hs
  have hwDefaultC' : M.mem wDefault C' := target.transitive W hW wDefault hwDefault
  let ρ : Env M 8 :=
    ⟨Fin.cases wDefault (Fin.cases s (Fin.cases W (Fin.cases Number (Fin.cases R
      (Fin.cases Codes (Fin.cases Pool (fun _ => Slots))))))), fun _ => Pool⟩
  let φ : BinarySchema 8 := {
    code := closedₛ jbtsg_reseed_row_m (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read (i w : M.Domain) : φ.denote ρ i w ↔
      Jbtsg_reseed_row_d Slots Pool Codes R Number W s wDefault i w := by
    simp only [φ, schema_eval, jbtsg_reseed_row_sat_l Z.1]
    rfl
  have total : ∀ i, M.mem i ω → ∃ w, M.mem w W ∧ φ.denote ρ i w := by
    intro i hi
    by_cases hsi : M.mem i Slots
    · obtain_dep ⟨p, _, hip⟩ := rows.2.1 i hsi
      obtain_dep ⟨q, hq, hqi, _⟩ := ((rowRead i p).mp hip).2
      obtain_dep ⟨z, hz, r, hr, hqzr⟩ := (pool.product q).mp hq
      obtain_dep ⟨w, hwr⟩ := (kp_pair_l (ZF.modelsKP Z)).total r s
      have hw : M.mem w W := (pool.candidate_product w).mpr ⟨r, hr, s, hs, hwr⟩
      exact ⟨w, hw, (read i w).mpr (Or.inl ⟨hsi, q, hq, z, hz, r, hr, hqi, hqzr, hwr⟩)⟩
    · exact ⟨wDefault, hwDefault, (read i wDefault).mpr (Or.inr ⟨hsi, fun _ => Iff.rfl⟩)⟩
  obtain_dep ⟨Selected, hSelected, selectedRows, spec⟩ :=
    sc_uniform_source_l Z target.omega target.transitive mc' target.theory φ
      (by simp only [schema_read, φ]; exact jbtsg_reseed_row_delta_l ..)
      ρ (Fin.cases hwDefaultC' (Fin.cases hsC' (Fin.cases hW (Fin.cases hNumber
        (Fin.cases hR (Fin.cases hCodes (Fin.cases hPool (fun _ => hSlots))))))))
      target.omega_mem hW total
  have selectedReadback : ∀ i w, M.mem i Slots → Rd_entry_d i w Selected →
      ∃ q p Wrow z r f a Tpos Tneg v wit,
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
        js_countable_formula_test_pool_candidate_l Z pool target.omega hq hs
      obtain_dep ⟨sameCode, sameRow⟩ := kpair_injective_l M hpair hqzr
      subst z' r'
      obtain_dep ⟨Wrow, _, hiWrow⟩ := testTable.records.2.1 i hi
      obtain_dep ⟨v, vpack, _⟩ := atoms p ((raw.bound_l hqp).2)
      obtain_dep ⟨wit, witpack, layout, hitA, hitB⟩ :=
        testTable.row i p Wrow hip hiWrow v vpack
      exact ⟨q, p, Wrow, z, r, f, a, Tpos, Tneg, v, wit,
        hq, hqi, hip, hqp, hiWrow, hz, hr, hs, hqzr, hwr, hf, henv, hcode,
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
  have selectedRootReadCommon : ∀ i x, M.mem i Slots →
      (Rd_entry_d i x SelectedRoots ↔
        ∃ w r, M.mem w W ∧ Rd_entry_d i w Selected ∧ M.mem r R ∧
          KPair_d M w r s ∧
          Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
            A Len RowParams PA PB PG PJ u r i x) := by
    intro i x hi
    constructor
    · intro hix
      obtain_dep ⟨_, w, hw, hiw, r', s', hr', _, hwr's', hchoice⟩ :=
        (selectedRootRead i x).mp hix
      rcases (read i w).mp (spec i w hiw) with
        ⟨_, q, _, z, _, r, hr, _, hqzr, hwr⟩ | ⟨hsi, _⟩
      · obtain ⟨sameRow, sameCandidate⟩ := kpair_injective_l M hwr's' hwr
        subst r' s'
        exact ⟨w, r, hw, hiw, hr, hwr, hchoice⟩
      · exact (hsi hi).elim
    · rintro ⟨w, r, hw, hiw, hr, hwr, hchoice⟩
      exact (selectedRootRead i x).mpr
        ⟨sub i hi, w, hw, hiw, r, s, hr, hs, hwr, hchoice⟩
  exact ⟨Selected, SelectedRoots, RootValues, hSelected, hSelectedRoots, hRootValues,
    selectedRows, selectedReadback, selectedRoots, rootValues, selectedRootRead,
    selectedRootReadCommon, rootValueRead⟩

/-- 消费实际坏树所选图，先由可数完备性实现原查询的目标真值，
    再用同一候选重新生成所选根值图。 -/
theoremₛ js_cover_countable_bad_tree_simultaneous_realization_l
    {ω κ Ksrc C' R' c' c V L X R D S C U A Len Params RowParams
      P PA PB PG Proj PJ f u J N π K K' Atoms Raw A₀ B₀
      Codes W E Compat D₀ Pool Number Pos Neg Slots Rows TestA TestB TestPool Saved
      Selected₀ Truth Measure : M.Domain}
    (hw : M.IsOmega ω)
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
    (raw : Fn0_d Pool Atoms Raw)
    (hSlots : M.mem Slots C') (hRows : M.mem Rows C')
    (hTestA : M.mem TestA C') (hTestB : M.mem TestB C')
    (hTestPool : M.mem TestPool C') (hSaved : M.mem Saved C')
    (sub : M.MemberSubset Slots ω)
    (rows : Fn0_d Slots Atoms Rows)
    (rowRead : ∀ k p, Rd_entry_d k p Rows ↔ M.mem k Slots ∧
      ∃ q, M.mem q Pool ∧ Rd_entry_d q k Number ∧ Rd_entry_d q p Raw)
    (testTable : Js_countable_test_tables_d ω N L K K' π Slots Rows S A₀ B₀
      TestA TestB TestPool Saved)
    (selected₀ : Fn0_d ω W Selected₀)
    (cc : FilterZF.Cc_d ω D Measure)
    (largePos : ∀ i q T, M.mem i Slots → M.mem i Truth →
      Rd_entry_d q i Number → Rd_entry_d q T Pos → M.mem T Measure)
    (largeNeg : ∀ i q T, M.mem i Slots → ¬ M.mem i Truth →
      Rd_entry_d q i Number → Rd_entry_d q T Neg → M.mem T Measure)
    (atoms : ∀ p, M.mem p Atoms → ∃ v, Rt_tuple_d v p ∧
      Js_countable_measure_atom_d ω L π v) :
    ∃ s Queries PosRows NegRows Chosen Selected SelectedRoots RootValues,
      M.mem s D ∧
      Fn0_d Slots Pool Queries ∧ Fn0_d Slots D₀ PosRows ∧
      Fn0_d Slots D₀ NegRows ∧ Fn0_d Slots Measure Chosen ∧
      (∀ i q, Rd_entry_d i q Queries ↔ M.mem i Slots ∧
        ∃ p, Rd_entry_d i p Rows ∧ Rd_entry_d q i Number ∧ Rd_entry_d q p Raw) ∧
      (∀ i T, Rd_entry_d i T PosRows ↔
        ∃ q, Rd_entry_d i q Queries ∧ Rd_entry_d q T Pos) ∧
      (∀ i T, Rd_entry_d i T NegRows ↔
        ∃ q, Rd_entry_d i q Queries ∧ Rd_entry_d q T Neg) ∧
      (∀ i T, Rd_entry_d i T Chosen ↔ M.mem i Slots ∧
        ((M.mem i Truth ∧ Rd_entry_d i T PosRows) ∨
          (¬ M.mem i Truth ∧ Rd_entry_d i T NegRows))) ∧
      (∀ i q P N, Rd_entry_d i q Queries → Rd_entry_d q P Pos → Rd_entry_d q N Neg →
        (M.mem s P ↔ M.mem i Truth) ∧ (M.mem s N ↔ ¬ M.mem i Truth)) ∧
      M.mem Selected C' ∧ M.mem SelectedRoots C' ∧ M.mem RootValues C' ∧
      Fn0_d ω W Selected ∧
      (∀ i w, M.mem i Slots → Rd_entry_d i w Selected →
        ∃ q p Wrow z r f a Tpos Tneg v wit,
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
          ∃ r s', M.mem r R ∧ M.mem s' D ∧ KPair_d M w r s' ∧
            Jcrp_copied_root_choice_d ω V L X f s' D S C U Params P Proj
              A Len RowParams PA PB PG PJ u r i x) ∧
      (∀ i x, M.mem i Slots → (Rd_entry_d i x SelectedRoots ↔
        ∃ w r, M.mem w W ∧ Rd_entry_d i w Selected ∧ M.mem r R ∧
          KPair_d M w r s ∧
          Jcrp_copied_root_choice_d ω V L X f s D S C U Params P Proj
            A Len RowParams PA PB PG PJ u r i x)) ∧
      (∀ i x, Rd_entry_d i x RootValues ↔
        ∃ r, M.mem r X ∧ Rd_entry_d i r SelectedRoots ∧ Rd_entry_d r x J) := by
  classical
  obtain_dep ⟨Queries, PosRows, NegRows, queries, posRows, negRows,
    queryRead, posRead, negRead⟩ :=
    js_cover_countable_bad_tree_query_rows_l Z pool rows rowRead
  have largePosRows : ∀ i T, M.mem i Truth → Rd_entry_d i T PosRows → M.mem T Measure := by
    intro i T truth hiT
    obtain_dep ⟨q, hq, hqT⟩ := (posRead i T).mp hiT
    obtain_dep ⟨hi, p, hip, hqi, hqp⟩ := (queryRead i q).mp hq
    exact largePos i q T hi truth hqi hqT
  have largeNegRows : ∀ i T, ¬ M.mem i Truth → Rd_entry_d i T NegRows → M.mem T Measure := by
    intro i T falsehood hiT
    obtain_dep ⟨q, hq, hqT⟩ := (negRead i T).mp hiT
    obtain_dep ⟨hi, p, hip, hqi, hqp⟩ := (queryRead i q).mp hq
    exact largeNeg i q T hi falsehood hqi hqT
  obtain_dep ⟨Chosen, chosen, chosenRead⟩ :=
    js_cover_countable_bad_tree_signed_rows_l Z posRows negRows largePosRows largeNegRows
  obtain_dep ⟨zero, _, hzero⟩ := hw.1.1
  obtain_dep ⟨wDefault, hwDefault, _⟩ := selected₀.2.1 zero hzero
  obtain_dep ⟨rDefault, _, sFallback, hsFallback, _⟩ :=
    (pool.candidate_product wDefault).mp hwDefault
  obtain_dep ⟨s, hs, hit⟩ :=
    js_cover_countable_bad_tree_common_candidate_l Z sub chosen cc hsFallback
  have truthRead i q P N (hq : Rd_entry_d i q Queries)
      (hp : Rd_entry_d q P Pos) (hn : Rd_entry_d q N Neg) :
      (M.mem s P ↔ M.mem i Truth) ∧ (M.mem s N ↔ ¬ M.mem i Truth) := by
    have hi := (queries.bound_l hq).1
    have complement := js_cover_countable_formula_negative_iff_l Z pool hp hn hs
    have positive : M.mem s P ↔ M.mem i Truth := by
      constructor
      · intro hsp
        apply Classical.byContradiction
        intro hfalse
        have hneg := hit i N ((chosenRead i N).mpr
          ⟨hi, Or.inr ⟨hfalse, (negRead i N).mpr ⟨q, hq, hn⟩⟩⟩)
        exact (complement.mp hneg) hsp
      · intro htrue
        exact hit i P ((chosenRead i P).mpr
          ⟨hi, Or.inl ⟨htrue, (posRead i P).mpr ⟨q, hq, hp⟩⟩⟩)
    exact ⟨positive, complement.trans (not_congr positive)⟩
  obtain_dep ⟨Selected, SelectedRoots, RootValues, hSelected, hSelectedRoots, hRootValues,
    selectedRows, selectedReadback, selectedRoots, rootValues, selectedRootRead,
    selectedRootReadCommon, rootValueRead⟩ :=
    js_cover_countable_bad_tree_reseed_root_values_l Z target mc' table hV hL hX hR hD hS hC hU
      hParams hP hProj hA hLen hRowParams hPA hPB hPG hPJ hf hJ rootGraph pool hW hCodes hPool
      hNumber raw hSlots hRows hTestA hTestB hTestPool hSaved sub rows rowRead testTable
      s hs wDefault hwDefault atoms
  exact ⟨s, Queries, PosRows, NegRows, Chosen, Selected, SelectedRoots, RootValues,
    hs, queries, posRows, negRows, chosen, queryRead, posRead, negRead, chosenRead,
    truthRead, hSelected, hSelectedRoots, hRootValues, selectedRows, selectedReadback,
    selectedRoots, rootValues, selectedRootRead, selectedRootReadCommon, rootValueRead⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
