import Mathlib

/- L-joshi-abc-cut-fde1680f0145d0d2ed92e628, module Conjectures.Cuts.Taskfde1680f0145d0d2ed92e628.
   zh: 负值翻转：对实数 A、B、C，A − B ≤ C 蕴含 −C ≤ B − A。
   en: Negation flip: for reals A, B, C, A - B ≤ C implies -C ≤ B - A.
   Method: note `x2 - x1 = -(x1 - x2)` by `ring`, negate the hypothesis with `neg_le_neg`,
   and rewrite the right-hand side. -/

theorem Conjectures.Cuts.Taskfde1680f0145d0d2ed92e628 :
    ∀ (x1 x2 x3 : ℝ), x1 - x2 ≤ x3 → -x3 ≤ x2 - x1 := by
  intro x1 x2 x3 h
  have hneg : -x3 ≤ -(x1 - x2) := neg_le_neg h
  have heq : -(x1 - x2) = x2 - x1 := by ring
  rw [heq] at hneg
  exact hneg
