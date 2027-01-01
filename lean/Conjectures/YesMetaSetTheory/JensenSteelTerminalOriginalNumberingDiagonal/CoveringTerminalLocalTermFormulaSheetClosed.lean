import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaMatrix


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

theorem pr_terminal_local_term_sheet_closed_l :
    (js_term_sheet_local_m (.bound 6) (.bound 2) (.bound 7)
      (.bound 8) (.bound 9) (.bound 3) (.bound 1) : Formula 1 10).FreeClosed :=
  js_term_sheet_local_m_freeClosed (.bound 6) (.bound 2) (.bound 7)
    (.bound 8) (.bound 9) (.bound 3) (.bound 1) rfl rfl rfl rfl rfl rfl rfl

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
