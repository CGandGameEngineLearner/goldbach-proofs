import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaBaseClosed


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

private theorem freeClosed_conj_iff {p q : Formula 1 10} :
    (.conj p q : Formula 1 10).FreeClosed ↔ p.FreeClosed ∧ q.FreeClosed := Iff.rfl

theorem pr_terminal_local_term_matrix_closed_l :
    pr_terminal_local_term_matrix_m.FreeClosed := by
  let p : Formula 1 10 :=
    .conj (js_term_sheet_local_m (.bound 6) (.bound 2) (.bound 7)
      (.bound 8) (.bound 9) (.bound 3) (.bound 1))
      (pc_at_m (.bound 1) .newest (.bound 5) (.bound 4))
  have hPair :
      (pr_cut_m (.bound 3) (.bound 2) : Formula 1 10).FreeClosed ∧
        (pr_base_m p : Formula 1 10).FreeClosed :=
    pr_terminal_local_term_cut_and_base_closed_l
  have hClosed :
      ((.conj (pr_cut_m (.bound 3) (.bound 2)) (pr_base_m p)) : Formula 1 10).FreeClosed :=
    (freeClosed_conj_iff).mpr hPair
  have hMatrixEq :
      pr_terminal_local_term_matrix_m =
        ((.conj (pr_cut_m (.bound 3) (.bound 2)) (pr_base_m p)) : Formula 1 10) := by
    rfl
  exact Eq.mp (congrArg (fun φ : Formula 1 10 => φ.FreeClosed) hMatrixEq).symm hClosed

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
