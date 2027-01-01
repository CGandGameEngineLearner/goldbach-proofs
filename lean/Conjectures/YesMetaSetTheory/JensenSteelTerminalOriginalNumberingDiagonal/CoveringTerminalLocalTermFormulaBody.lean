import Conjectures.YesMetaSetTheory.JensenSteelTerminalOriginalNumberingDiagonal.CoveringTerminalLocalTermSyntax


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

noncomputable def pr_terminal_local_term_body_m {d : Nat}
    (κ p Q q U D F n a x : Term d) : Formula 1 d :=
  .conj (pr_cut_m U D) (pr_base_m (.conj
    (js_term_sheet_local_m κ D p Q q U F) (pc_at_m F n a x)))

theoremₛ pr_terminal_local_term_body_delta_l {d : Nat}
    (κ p Q q U D F n a x : Term d) :
    Pr_delta_d (pr_terminal_local_term_body_m κ p Q q U D F n a x) :=
  .conj (.cut U D) (.pure (.conj (js_term_sheet_local_delta_l κ D p Q q U F) (pc_at_delta_l F n a x)))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
