/-
Chebyshev psi: the `0.94 * sqrt(x)` bound on `11 < x <= 10^19`.

Two trusted inputs, deliberately separated:

* `ResearchSupport.Numerics.ButheTable1` contains Buethe's printed Table 1 as
  row-level data (auditable) and derives the bound on the table's own domain
  `1e10 <= x <= 1.024e19` (the imported `psi_error_bound_094_table`);
* `psi_error_bound_094_small` is the paper's statement on the range that the
  table does not cover, `11 < x <= 1e10`. Buethe 2018, Math. Comp. 87,
  Theorem 2(a) is stated for `11 < x <= 10^19`; this axiom records its
  small-range part, which the paper obtains by finite verification rather than
  by the table. It is the one named input of this file.

Naming, for consumer compatibility:

* `psi_error_bound_094`, `psi_upper_094`, `psi_lower_094` take `1e10 <= x`
  (the table's domain) and rest only on `table1_bounds`;
* `psi_error_bound_094_full`, `psi_upper_094_full`, `psi_lower_094_full` take
  the paper's hypothesis `11 < x` on the full range `11 < x <= 1e19` and rest on
  both inputs;
* the `_small` and `_table` variants are the two halves separately.

Historical note: an earlier revision of this file claimed that the `0.94`
envelope "visibly fails" below `1e10` (quoting a ratio of about 13 at
`x = 10^6`). That numerical claim was wrong. An independent audit (discussion
#8254) computes `sup |(t - psi t)/sqrt t| = 0.8518` on `(11, 3.2e11]`, attained
at `t = 17`, and the exact violation set below `1e6` is a union of intervals all
below `11`, the last one `(10.9413, 11)`; `psi(1e6) = 999586.5975`, ratio
`+0.4134`. The table starts at `1e10` because that is where Buethe's printed rows
begin, not because the envelope fails below it.
-/
import Mathlib.NumberTheory.Chebyshev
import ResearchSupport.Numerics.ButheTable1

namespace ResearchSupport.Numerics

/-- Buethe 2018, Theorem 2(a), on the range not covered by the printed table:
`11 < x <= 10^10` implies `|psi(x) - x| <= 0.94 * sqrt(x)`.

The paper's theorem is stated for `11 < x <= 10^19`; this records its
small-range part, obtained there by finite verification. It is the one named
input of this file. -/
axiom psi_error_bound_094_small (x : ℝ) (h11 : 11 < x)
    (h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)) :
    |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * Real.sqrt x

/-- Table-domain two-sided bound, `1e10 <= x <= 1e19` (rests on `table1_bounds`). -/
theorem psi_error_bound_094 (x : ℝ) (h10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * Real.sqrt x :=
  psi_error_bound_094_table x h10 h19

/-- Full paper range, `11 < x <= 1e19`: table part for `x >= 1e10`, cited
small-range part below. -/
theorem psi_error_bound_094_full (x : ℝ) (h11 : 11 < x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * Real.sqrt x := by
  rcases le_total x ((10 : ℝ) ^ (10 : ℕ)) with hsmall | hbig
  · exact psi_error_bound_094_small x h11 hsmall
  · exact psi_error_bound_094_table x hbig h19

/-- Upper side on the table domain, `1e10 <= x <= 1e19`. -/
theorem psi_upper_094 (x : ℝ) (h10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    Chebyshev.psi x - x ≤ (0.94 : ℝ) * Real.sqrt x :=
  (abs_le.mp (psi_error_bound_094 x h10 h19)).2

/-- Lower side on the table domain, `1e10 <= x <= 1e19`. -/
theorem psi_lower_094 (x : ℝ) (h10 : (10 : ℝ) ^ (10 : ℕ) ≤ x)
    (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    -((0.94 : ℝ) * Real.sqrt x) ≤ Chebyshev.psi x - x :=
  (abs_le.mp (psi_error_bound_094 x h10 h19)).1

/-- Upper side on the paper's full range `11 < x <= 1e19`. -/
theorem psi_upper_094_full (x : ℝ) (h11 : 11 < x) (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    Chebyshev.psi x - x ≤ (0.94 : ℝ) * Real.sqrt x :=
  (abs_le.mp (psi_error_bound_094_full x h11 h19)).2

/-- Lower side on the paper's full range `11 < x <= 1e19`. -/
theorem psi_lower_094_full (x : ℝ) (h11 : 11 < x) (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    -((0.94 : ℝ) * Real.sqrt x) ≤ Chebyshev.psi x - x :=
  (abs_le.mp (psi_error_bound_094_full x h11 h19)).1

/-- Upper side on the small range only (`11 < x <= 1e10`), using just the cited
small-range input. -/
theorem psi_upper_094_small (x : ℝ) (h11 : 11 < x) (h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)) :
    Chebyshev.psi x - x ≤ (0.94 : ℝ) * Real.sqrt x :=
  (abs_le.mp (psi_error_bound_094_small x h11 h10)).2

/-- Lower side on the small range only (`11 < x <= 1e10`), using just the cited
small-range input. -/
theorem psi_lower_094_small (x : ℝ) (h11 : 11 < x) (h10 : x ≤ (10 : ℝ) ^ (10 : ℕ)) :
    -((0.94 : ℝ) * Real.sqrt x) ≤ Chebyshev.psi x - x :=
  (abs_le.mp (psi_error_bound_094_small x h11 h10)).1

end ResearchSupport.Numerics
