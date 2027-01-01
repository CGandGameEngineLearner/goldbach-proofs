import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaMatrix


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

theorem pr_terminal_local_term_cut_closed_l :
    (pr_cut_m (.bound 3) (.bound 2) : Formula 1 10).FreeClosed :=
  pr_cut_closed_l (.bound 3) (.bound 2) rfl rfl

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
