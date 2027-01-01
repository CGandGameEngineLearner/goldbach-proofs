import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaMatrixClosed


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

theorem pr_terminal_local_term_closed_l : pr_terminal_local_term_m.FreeClosed := by
  exact (rt_exists_closed_l (d := 6) (n := 4) pr_terminal_local_term_matrix_m).mpr
    pr_terminal_local_term_matrix_closed_l

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
