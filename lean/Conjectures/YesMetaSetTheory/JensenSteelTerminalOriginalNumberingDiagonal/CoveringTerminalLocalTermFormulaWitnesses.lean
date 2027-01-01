import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaMatrix


/-! # 末端读回的四个存在见证 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

private theorem pr_terminal_local_term_body_sat_l (k : M.Models KP) {c X A R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X A R) (tr : M.TransitiveSet X)
    {d} (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d)
    (κ p Q q U D F n a x : Term d) :
    Formula.satisfies ρ (pr_terminal_local_term_body_m κ p Q q U D F n a x) ↔
      Ra_cut_d A (U.eval ρ).val (D.eval ρ).val ∧
        Js_term_sheet_local_d k (κ.eval ρ).val (D.eval ρ).val (p.eval ρ).val
          (Q.eval ρ).val (q.eval ρ).val (U.eval ρ).val (F.eval ρ).val ∧
        Pc_at_d (F.eval ρ).val (n.eval ρ).val (a.eval ρ).val (x.eval ρ).val := by
  let ξ : Env M d := pr_env_l (kp_pair_l k) (hs := hs) ρ
  let sheet : Formula 1 d := js_term_sheet_local_m κ D p Q q U F
  let root : Formula 1 d := pc_at_m F n a x
  let matrix : Formula 1 d := .conj sheet root
  have matrixDelta : matrix.IsDelta0 :=
    .conj (js_term_sheet_local_delta_l κ D p Q q U F) (pc_at_delta_l F n a x)
  have cutRead : Formula.satisfies ρ (pr_cut_m U D) ↔
      Ra_cut_d A (U.eval ρ).val (D.eval ρ).val :=
    pr_cut_term_sat_l (kp_pair_l k) k hs tr ρ U D
  have baseRead : Formula.satisfies ρ (pr_base_m matrix) ↔ Formula.satisfies ξ matrix :=
    pr_base_sat_l (kp_pair_l k) k hs tr ρ matrix matrixDelta
  have sheetRead : Formula.satisfies ξ sheet ↔
      Js_term_sheet_local_d k (κ.eval ρ).val (D.eval ρ).val (p.eval ρ).val
        (Q.eval ρ).val (q.eval ρ).val (U.eval ρ).val (F.eval ρ).val := by
    simpa only [ξ, pr_eval_l (kp_pair_l k) (hs := hs) ρ] using
      js_term_sheet_local_sat_l k ξ κ D p Q q U F
  have rootRead : Formula.satisfies ξ root ↔
      Pc_at_d (F.eval ρ).val (n.eval ρ).val (a.eval ρ).val (x.eval ρ).val := by
    simpa only [ξ, pr_eval_l (kp_pair_l k) (hs := hs) ρ] using pc_at_sat_l k.1 ξ F n a x
  have matrixRead := (Formula.satisfies_conj_iff ξ sheet root).trans (and_congr sheetRead rootRead)
  unfold pr_terminal_local_term_body_m
  exact (Formula.satisfies_conj_iff ρ (pr_cut_m U D) (pr_base_m matrix)).trans
    (and_congr cutRead (baseRead.trans matrixRead))

theorem pr_terminal_local_term_witnesses_l (k : M.Models KP) {B S c R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c S B R) (tr : M.TransitiveSet S)
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) 6) :
    Formula.satisfies ρ pr_terminal_local_term_m ↔ ∃ n, M.mem n S ∧
      Js_term_found_d k (ρ.bound 2).val B (ρ.bound 3).val (ρ.bound 4).val (ρ.bound 5).val
        S n (ρ.bound 1).val (ρ.bound 0).val := by
  let κ := (ρ.bound 2).val
  let p := (ρ.bound 3).val
  let Q := (ρ.bound 4).val
  let q := (ρ.bound 5).val
  let a := (ρ.bound 1).val
  let x := (ρ.bound 0).val
  let checked (v : Fin 4 → {y // M.mem y S}) : Prop :=
    Ra_cut_d B (v 3).val (v 2).val ∧
    Js_term_sheet_local_d k κ (v 2).val p Q q (v 3).val (v 1).val ∧
    Pc_at_d (v 1).val (v 0).val a x
  have read (v : Fin 4 → {y // M.mem y S}) :
      Formula.satisfies (rt_push_d ρ 4 v) pr_terminal_local_term_matrix_m ↔ checked v := by
    let η := rt_push_d ρ 4 v
    have heightSlot : η.bound 0 = v 0 := rt_push_new_l ρ v 0
    have tableSlot : η.bound 1 = v 1 := rt_push_new_l ρ v 1
    have traceSlot : η.bound 2 = v 2 := rt_push_new_l ρ v 2
    have boundSlot : η.bound 3 = v 3 := rt_push_new_l ρ v 3
    have valueSlot : η.bound 4 = ρ.bound 0 := rt_push_old_l ρ v 0
    have labelSlot : η.bound 5 = ρ.bound 1 := rt_push_old_l ρ v 1
    have cardinalSlot : η.bound 6 = ρ.bound 2 := rt_push_old_l ρ v 2
    have parameterSlot : η.bound 7 = ρ.bound 3 := rt_push_old_l ρ v 3
    have squareSlot : η.bound 8 = ρ.bound 4 := rt_push_old_l ρ v 4
    have numberingSlot : η.bound 9 = ρ.bound 5 := rt_push_old_l ρ v 5
    refine (pr_terminal_local_term_body_sat_l k hs tr η
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 3) (.bound 2)
      (.bound 1) .newest (.bound 5) (.bound 4)).trans ?_
    change (Ra_cut_d B (η.bound 3).val (η.bound 2).val ∧
      Js_term_sheet_local_d k (η.bound 6).val (η.bound 2).val (η.bound 7).val
        (η.bound 8).val (η.bound 9).val (η.bound 3).val (η.bound 1).val ∧
      Pc_at_d (η.bound 1).val (η.bound 0).val (η.bound 5).val (η.bound 4).val) ↔ checked v
    simp only [checked, heightSlot, tableSlot, traceSlot, boundSlot, valueSlot, labelSlot,
      cardinalSlot, parameterSlot, squareSlot, numberingSlot, κ, p, Q, q, a, x]
  have witnessRead : Formula.satisfies ρ pr_terminal_local_term_m ↔ ∃ v, checked v :=
    (rt_exists_sat_l (n := 4) ρ pr_terminal_local_term_matrix_m).trans (exists_congr read)
  refine witnessRead.trans ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩
    obtain ⟨cut, sheet, root⟩ := hv
    have localProof : Js_term_found_d k κ B p Q q S (v 0).val a x :=
      ⟨(v 3).val, (v 3).property, (v 2).val, (v 2).property,
        (v 1).val, sheet.2.1, cut, sheet, root⟩
    exact ⟨(v 0).val, (v 0).property, localProof⟩
  · rintro ⟨n, nS, localProof⟩
    obtain_dep ⟨U, uS, D, dS, F, fU, cut, sheet, root⟩ := localProof
    let v : Fin 4 → {y // M.mem y S} := fun i =>
      [⟨n, nS⟩, ⟨F, tr U uS F fU⟩, ⟨D, dS⟩, ⟨U, uS⟩].get i
    exact ⟨v, cut, sheet, root⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
