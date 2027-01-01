import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaCutClosed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaSheetClosed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermFormulaRootClosed


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

theorem pr_terminal_local_term_base_closed_l :
    (pr_base_m (.conj
      (js_term_sheet_local_m (.bound 6) (.bound 2) (.bound 7)
        (.bound 8) (.bound 9) (.bound 3) (.bound 1))
      (pc_at_m (.bound 1) .newest (.bound 5) (.bound 4))) : Formula 1 10).FreeClosed :=
  pr_base_closed_l _
    ⟨pr_terminal_local_term_sheet_closed_l, pr_terminal_local_term_root_closed_l⟩

 theorem pr_terminal_local_term_cut_and_base_closed_l :
    (pr_cut_m (.bound 3) (.bound 2) : Formula 1 10).FreeClosed ∧
      (pr_base_m (.conj
        (js_term_sheet_local_m (.bound 6) (.bound 2) (.bound 7)
          (.bound 8) (.bound 9) (.bound 3) (.bound 1))
        (pc_at_m (.bound 1) .newest (.bound 5) (.bound 4))) : Formula 1 10).FreeClosed :=
  ⟨pr_terminal_local_term_cut_closed_l, pr_terminal_local_term_base_closed_l⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
