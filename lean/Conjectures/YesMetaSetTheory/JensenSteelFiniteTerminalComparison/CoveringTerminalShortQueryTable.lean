import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalPowerCode

/-! # 原短扩张子码的候选查询图

查询的一条记录保留一个实际共同支撑及候选测试在原码中的下标。
在拥有者中先用共同平方编号压缩输入，再沿覆盖基数的子集回传恢复原查询。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}}

set_predicate Js_short_candidate_d / js_short_candidate_m
    (ω ν B K L R J T D number a f b g r) in M :=
  ⟪∃ c ∈ J, ∃ test ∈ T, ∃ d ∈ D,
    eb_pair(d, c, test) ∧ esp_entry(d, r, number) ∧
      Eb_constraint_d(ω, ν, B, L, K, R, a, f, b, g, c, test)⟫

private theoremₛ js_short_candidate_delta_l {d}
    (ω ν B K L R J T D number a f b g r : Term d) :
    (js_short_candidate_m ω ν B K L R J T D number a f b g r).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (eb_constraint_delta_l ..)))))

set_predicate Js_short_query_test_d / js_short_query_test_m
    (ω ν B K L R J T D number μ A G repIndex ordinalRows p r) in M :=
  ⟪∃ i ∈ μ, ∃ x ∈ μ, ∃ v ∈ A, ∃ w ∈ A,
    eb_pair(p, i, x) ∧ esp_entry(v, i, repIndex) ∧ esp_entry(x, w, ordinalRows) ∧
    ∃ a ∈ J, ∃ f ∈ G, ∃ b ∈ J, ∃ g ∈ G,
      eb_pair(v, a, f) ∧ eb_pair(w, b, g) ∧
        Js_short_candidate_d(ω, ν, B, K, L, R, J, T, D, number, b, g, a, f, r)⟫

private theoremₛ js_short_query_test_delta_l {d}
    (ω ν B K L R J T D number μ A G repIndex ordinalRows p r : Term d) :
    (js_short_query_test_m ω ν B K L R J T D number μ A G repIndex ordinalRows p r).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  apply Formula.IsDelta0.conj (kpair0_delta_l ..)
  apply Formula.IsDelta0.conj (rd_entry0_delta_l ..)
  apply Formula.IsDelta0.conj (rd_entry0_delta_l ..)
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (js_short_candidate_delta_l ..))

variable (Z : M.Models ZF)

/-- 分离所有候选码位。值域的有界隶属图由原函数池在拥有者内生成。 -/
theoremₛ js_cover_short_query_table_l
    {ω μ K₀ X S κO KO O RO ν K B J A G T D number P qSquare repIndex ordinalRows : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K₀ X S) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κO KO O RO)
    (hμO : M.mem μ O) (hνO : M.mem ν O) (hKO : M.mem K O)
    (hBO : M.mem B O) (hJO : M.mem J O) (hAO : M.mem A O) (hGO : M.mem G O)
    (hTO : M.mem T O) (hDO : M.mem D O) (hnumberO : M.mem number O)
    (hPO : M.mem P O) (hqO : M.mem qSquare O) (hPW : M.mem P X) (hqW : M.mem qSquare X)
    (hrepO : M.mem repIndex O) (hordinalO : M.mem ordinalRows O)
    (productP : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) P μ μ)
    (squareNumber : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) qSquare P μ)
    (returnPower : ∀ C, M.mem C O → M.MemberSubset C μ → M.mem C X) :
    ∃ L R Q, M.mem Q X ∧
      (∀ f, M.mem f G → ∀ s v, Rd_entry_d s v f → M.mem v L) ∧
      (∀ v w, Rd_entry_d v w R ↔ M.mem v L ∧ M.mem w L ∧ M.mem v w) ∧
      ∀ p r, Rd_entry_d p r Q ↔ M.mem p P ∧ M.mem r μ ∧
        Js_short_query_test_d ω ν B K L R J T D number μ A G repIndex ordinalRows p r := by
  obtain_dep ⟨_, ownerModel⟩ := owner.code
  obtain_dep ⟨_, rootModel⟩ := root.code
  have algebra := owner.algebra_l (ZF.modelsKP Z)
  obtain_dep ⟨F, hFO, allGraphs⟩ := algebra.union G hGO
  obtain_dep ⟨L, hLO, envelope⟩ := algebra.envelope_l hFO
  have bounds f (hf : M.mem f G) s v (entry : Rd_entry_d s v f) : M.mem v L := by
    obtain_dep ⟨p, pair, hp⟩ := entry
    exact (envelope s v ⟨p, pair, (allGraphs p).mpr ⟨f, hf, hp⟩⟩).2
  let membership : BinarySchema 0 := { code := .mem 1 0 }
  obtain_dep ⟨R, hRO, _, reads⟩ := sc_relation_source_l Z owner.omega owner.transitive ownerModel
    owner.theory membership (.mem ..) ⟨Fin.elim0, fun _ => L⟩ (fun i => Fin.elim0 i) hLO hLO
  have memberGraph v w : Rd_entry_d v w R ↔ M.mem v L ∧ M.mem w L ∧ M.mem v w :=
    (reads v w).trans (and_congr_right fun _ => and_congr_right fun _ => Iff.rfl)
  let ρ : Env M 17 := ⟨Fin.cases P (Fin.cases qSquare (Fin.cases ω (Fin.cases ν
    (Fin.cases B (Fin.cases K (Fin.cases L (Fin.cases R (Fin.cases J (Fin.cases T
      (Fin.cases D (Fin.cases number (Fin.cases μ (Fin.cases A (Fin.cases G
        (Fin.cases repIndex (fun _ => ordinalRows)))))))))))))))), fun _ => μ⟩
  let φ : BinarySchema 17 := {
    code := closedₛ (Formula.existsMem (.bound 2) (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
      (js_short_query_test_m (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
        (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 15)
        (.bound 16) (.bound 17) (.bound 18) (.bound 19) .newest (.bound 1)))) }
  have sat j r : φ.denote ρ j r ↔ ∃ p, M.mem p P ∧ Rd_entry_d p j qSquare ∧
      Js_short_query_test_d ω ν B K L R J T D number μ A G repIndex ordinalRows p r := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, js_short_query_test_sat_l Z.1]
    rfl
  obtain_dep ⟨Q₀, hQ₀O, shape, compressed⟩ := sc_relation_source_l Z owner.omega
    owner.transitive ownerModel owner.theory φ (by
      simp only [schema_read, φ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (js_short_query_test_delta_l ..)))
    ρ (Fin.cases hPO (Fin.cases hqO (Fin.cases owner.omega_mem (Fin.cases hνO
      (Fin.cases hBO (Fin.cases hKO (Fin.cases hLO (Fin.cases hRO (Fin.cases hJO (Fin.cases hTO
        (Fin.cases hDO (Fin.cases hnumberO (Fin.cases hμO (Fin.cases hAO (Fin.cases hGO
          (Fin.cases hrepO (fun _ => hordinalO))))))))))))))))) hμO hμO
  have readCode j r : Rd_entry_d j r Q₀ ↔ M.mem j μ ∧ M.mem r μ ∧
      ∃ p, M.mem p P ∧ Rd_entry_d p j qSquare ∧
        Js_short_query_test_d ω ν B K L R J T D number μ A G repIndex ordinalRows p r :=
    (compressed j r).trans (and_congr_right fun _ => and_congr_right fun _ => sat j r)
  have sub : M.MemberSubset Q₀ P := by
    intro z hz
    obtain_dep ⟨j, r, pair⟩ := shape z hz
    obtain_dep ⟨hj, hr, _⟩ := (readCode j r).mp ⟨z, pair, hz⟩
    exact (productP z).mpr ⟨j, hj, r, hr, pair⟩
  have hQ₀W := js_cover_terminal_relation_mem_l Z root owner.transitive ownerModel owner.theory
    hμO hqW hqO productP squareNumber returnPower hQ₀O sub
  let η : Env M 3 := ⟨Fin.cases μ (Fin.cases qSquare (fun _ => Q₀)), fun _ => μ⟩
  let ψ : BinarySchema 3 := {
    code := closedₛ (Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m .newest (.bound 1) (.bound 5)))) }
  have read p r : ψ.denote η p r ↔ ∃ j, M.mem j μ ∧
      Rd_entry_d p j qSquare ∧ Rd_entry_d j r Q₀ := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨Q, hQW, _, expanded⟩ := sc_relation_source_l Z root.omega root.transitive
    rootModel root.theory ψ (by
      simp only [schema_read, ψ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
    η (Fin.cases root.cardinal_mem (Fin.cases hqW (fun _ => hQ₀W))) hPW root.cardinal_mem
  refine ⟨L, R, Q, hQW, bounds, memberGraph, fun p r => (expanded p r).trans ?_⟩
  apply and_congr_right
  intro hp
  apply and_congr_right
  intro hr
  refine (read p r).trans ⟨?_, ?_⟩
  · rintro ⟨j, _, hpj, hjr⟩
    obtain_dep ⟨_, _, p', _, hp'j, test⟩ := (readCode j r).mp hjr
    exact squareNumber.2 p' p j hp'j hpj ▸ test
  · intro test
    obtain_dep ⟨j, hj, hpj⟩ := squareNumber.1.2.2 p hp
    exact ⟨j, hj, hpj, (readCode j r).mpr ⟨hj, hr, p, hp, hpj, test⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
