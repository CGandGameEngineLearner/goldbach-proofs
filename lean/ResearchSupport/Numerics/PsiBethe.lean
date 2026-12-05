/-
Trusted numerical input for the Chebyshev psi family.

Primary source: J. Buethe, "An analytic method for bounding psi(x)",
Math. Comp. 87 (2018) 1991-2009, Theorem 2(a):

  |psi(x) - x| <= 0.94 * sqrt(x)   for every real 11 < x <= 10^19 .

The paper derives this from an explicit computation over the first zeros of the
Riemann zeta function (reported at roughly 1450 CPU-hours and 340 GB of data).
That computation cannot be replayed inside the platform netroom, and no kernel
proof of the statement exists in this repository.

This module records the published statement once, with its source, so that task
files which need only this input cite it in one place instead of restating
floating-point constants in every file. It is a literature input, not a kernel
proof: nothing here re-derives the bound, and the checker lists it among the
axioms a proof rests on (see lean/CheckLemma.lean, allowedAxioms).

Scope: psi only, 11 < x <= 10^19. Tasks whose range leaves this window (for
example x > 10^19, or the theta-side bounds) are NOT discharged by this module;
those need their own trusted inputs (e.g. a future Numerics.ApPsiBmor).
-/
import Mathlib.NumberTheory.Chebyshev

namespace ResearchSupport.Numerics

/-- Buethe 2018, Math. Comp. 87 (2018) 1991-2009, Theorem 2(a).

Trusted input: for `11 < x <= 10^19`, `|Chebyshev.psi x - x| <= 0.94 * sqrt x`. -/
axiom psi_error_bound_094 :
    ∀ x : ℝ, 11 < x → x ≤ (10 : ℝ) ^ (19 : ℕ) →
      |Chebyshev.psi x - x| ≤ (0.94 : ℝ) * Real.sqrt x

/-- Upper side of the trusted bound: `psi x - x <= 0.94 * sqrt x`. -/
theorem psi_upper_094 (x : ℝ) (h11 : 11 < x) (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    Chebyshev.psi x - x ≤ (0.94 : ℝ) * Real.sqrt x :=
  (abs_le.mp (psi_error_bound_094 x h11 h19)).2

/-- Lower side of the trusted bound: `-(0.94 * sqrt x) <= psi x - x`. -/
theorem psi_lower_094 (x : ℝ) (h11 : 11 < x) (h19 : x ≤ (10 : ℝ) ^ (19 : ℕ)) :
    -((0.94 : ℝ) * Real.sqrt x) ≤ Chebyshev.psi x - x :=
  (abs_le.mp (psi_error_bound_094 x h11 h19)).1

end ResearchSupport.Numerics
