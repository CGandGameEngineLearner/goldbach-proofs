/-
Trusted numerical input for the arithmetic-progression psi family.

Primary source: M. A. Bennett, G. Martin, K. O'Bryant, A. Rechnitzer,
"Explicit bounds for primes in arithmetic progressions",
Illinois J. Math. 62 (2018) 427-532, Theorem 1.1 (eqs. (1.9)-(1.11));
arXiv:1802.00085v3, Theorem 1. In the small-modulus corollary form:

  for integers 3 <= q <= 10^4, gcd(a, q) = 1, and real x >= 8 * 10^9,
  |psi(x; q, a) - x / phi(q)| < x / (840 * log x).

This is the printed inequality (1.9) with c_psi(q) <= c_0(q) = 1/840 (1.10) and
x_psi(q) <= x_0(q) = 8 * 10^9 (1.11) substituted. It is the explicit AP bound
consumed by the pool's psi-in-AP tasks.

The axiom is the single trusted input of this file. The bridge `psiAP_nat`
below is a proof, not an axiom: it identifies the real-variable definition with
the pool's filtered natural-number sum.
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

open scoped BigOperators

namespace ResearchSupport.Numerics

/-- `psi(x; q, a) = sum_{n <= x, n = a (mod q)} Lambda(n)`, the paper's
`psi(x; q, a)` (BMOBR, eq. (1.5)), as a function of the real variable `x`. -/
noncomputable def psiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0

/-- Bennett-Martin-O'Bryant-Rechnitzer, Illinois J. Math. 62 (2018),
Theorem 1.1, small-modulus corollary: `3 <= q <= 10^4`, `gcd(a, q) = 1`,
`x >= 8 * 10^9` imply `|psi(x; q, a) - x / phi(q)| < x / (840 * log x)`. -/
axiom bmobr_thm1_1_blanket (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq4 : q ≤ 10 ^ 4) (ha : a.Coprime q)
    (hx : (8 * 10 ^ 9 : ℝ) ≤ x) :
    |psiAP x q a - x / (q.totient : ℝ)| < x / (840 * Real.log x)

/-- The real-variable `psiAP` at a natural argument is exactly the pool's
filtered sum `sum x in range (n + 1) with x % q = a % q, Lambda x`. -/
theorem psiAP_nat (q a n : ℕ) :
    psiAP (n : ℝ) q a =
      ∑ x ∈ Finset.range (n + 1),
        if x % q = a % q then ArithmeticFunction.vonMangoldt x else 0 := by
  unfold psiAP
  rw [Nat.floor_natCast]

/-- Filter form of `psiAP_nat`, matching the pool's task statements verbatim:
`∑ x ∈ range (n + 1) with x % q = a % q, Lambda x`. -/
theorem psiAP_nat_filter (q a n : ℕ) :
    psiAP (n : ℝ) q a =
      ∑ x ∈ (Finset.range (n + 1)).filter (fun x => x % q = a % q),
        ArithmeticFunction.vonMangoldt x := by
  rw [psiAP_nat, Finset.sum_filter]

end ResearchSupport.Numerics
