/-
Chebyshev psi: the `0.94 * sqrt(x)` bound on `1e10 <= x <= 10^19`.

This module derives the bound from the row-level trusted data in
`ResearchSupport.Numerics.ButheTable1` (Buthe 2018, Math. Comp. 87,
Table 1), which records the paper's printed per-row inequalities together with
a kernel-checked transcription test. There is no global `psi` axiom here: the
only trusted input is the table, in `ButheTable1.table1_bounds`.

Source: J. Buethe, "An analytic method for bounding psi(x)",
Math. Comp. 87 (2018) 1991-2009, Table 1.

Domain note: the table's first row starts at `10^10`, and the small range is not
covered by the table. The classical `0.94 sqrt x` envelope also visibly fails on
that small range (e.g. at `x = 10^6` the ratio `|psi(x)-x|/sqrt(x)` is about 13),
so the derived statement is stated for `x >= 10^10`, the table's own domain.
-/
import Mathlib.NumberTheory.Chebyshev
import ResearchSupport.Numerics.ButheTable1

namespace ResearchSupport.Numerics

/-- Two-sided `0.94 * sqrt(x)` bound for `1e10 <= x <= 10^19`, derived from the
table rows (no global axiom). -/
theorem psi_error_bound_094 (x : ℝ) (h10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * Real.sqrt x :=
  psi_error_bound_094_table x h10 h19

/-- Upper side of the bound: `psi x - x <= 0.94 * sqrt x`. -/
theorem psi_upper_094 (x : ℝ) (h10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    Chebyshev.psi x - x ≤ (0.94 : ℝ) * Real.sqrt x :=
  (abs_le.mp (psi_error_bound_094 x h10 h19)).2

/-- Lower side of the bound: `-(0.94 * sqrt x) <= psi x - x`. -/
theorem psi_lower_094 (x : ℝ) (h10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    -((0.94 : ℝ) * Real.sqrt x) ≤ Chebyshev.psi x - x :=
  (abs_le.mp (psi_error_bound_094 x h10 h19)).1

end ResearchSupport.Numerics
