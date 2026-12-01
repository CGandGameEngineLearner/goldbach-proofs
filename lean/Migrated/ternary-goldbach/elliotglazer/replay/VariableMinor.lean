import MinorOnly

open Real TernaryGoldbach GoldbachEnergy
namespace GoldbachFinite

/-- Increasing the finite cutoff removes every minor-arc check below the new height. -/
theorem ternary_of_variable_minor (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {H B : ℕ} (hlo : 2*10^19 ≤ H) (ht : H ≤ 10^27) (hb : 100328530944 ≤ B)
    (he : Even B) (hw : 126.2 * Real.sqrt (H:ℝ) + 2 ≤ (B:ℝ)) (bg : BinaryGoldbachUpTo B)
    (minor : ∀ n : ℕ, Odd n → H ≤ n → Real.log n < 56 → MinorBudgetAt n) : Statement := by
  apply statement_of_upTo_of_from (through_height_of_rh rh ht hb he hw bg)
  intro n ho hn
  have h := hlo.trans hn
  by_cases hl : Real.log n < 56
  · exact large_from_numeric rh grh ho h (minor n ho hn hl) (major_budget_bounded (by exact_mod_cast h) hl.le)
  · exact large_from_log56 rh grh ho h (le_of_not_gt hl)

#print axioms ternary_of_variable_minor
end GoldbachFinite
