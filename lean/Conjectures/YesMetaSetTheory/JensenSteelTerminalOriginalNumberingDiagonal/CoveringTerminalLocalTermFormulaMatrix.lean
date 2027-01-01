import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaBody


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

noncomputable def pr_terminal_local_term_matrix_m : Formula 1 (6 + 4) :=
  pr_terminal_local_term_body_m
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 3) (.bound 2)
    (.bound 1) .newest (.bound 5) (.bound 4)

/-- 参数槽从新到旧依次为返回值、原项号、κ、标准参数和原配对编号的两个集合。 -/
noncomputable def pr_terminal_local_term_m : Formula 1 6 :=
  rt_exists_m 4 pr_terminal_local_term_matrix_m

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
