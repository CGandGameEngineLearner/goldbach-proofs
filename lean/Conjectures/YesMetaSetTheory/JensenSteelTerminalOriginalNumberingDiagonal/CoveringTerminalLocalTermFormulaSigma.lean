import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaMatrix


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

theorem pr_terminal_local_term_sigma_l : Pr_sigma1_d pr_terminal_local_term_m := by
  have matrixDelta : Pr_delta_d pr_terminal_local_term_matrix_m :=
    pr_terminal_local_term_body_delta_l
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 3) (.bound 2)
      (.bound 1) .newest (.bound 5) (.bound 4)
  exact (Pr_sigma1_d.bounded matrixDelta).rt_exists_l (d := 6) (n := 4)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
