/-
Trusted numerical input: Bennett-Martin-O'Bryant-Rechnitzer, Theorem 1.9 (psi part).

Primary source: M. A. Bennett, G. Martin, K. O'Bryant, A. Rechnitzer,
"Explicit bounds for primes in arithmetic progressions",
Illinois J. Math. 62 (2018) 427-532, Theorem 1.9 (psi part), arXiv:1802.00085v3.

Theorem 1.9 states, for integers `1 <= q <= 10^5` and `gcd(a, q) = 1`, and for
`x <= x_2(q)`, the maximum bound

  max_{1 <= y <= x} |psi(y; q, a) - y / phi(q)| <= 1.745 * sqrt(x),

with the piecewise range
`x_2(q) = 10^12` for `q = 1`; `x_2(q) = x_2(q/2)` for `q = 2 (mod 4)`; `x_2(q) = 4 * 10^13`
for `q in {3, 4, 5}`; and `x_2(q) = 10^13` for `5 < q <= 10^5`.
In particular `x_2(q) >= 10^13` for every `q >= 3`.

The pool's `4 * sqrt(x)` tasks have `q <= 105` and `x <= 10^13`, so the pointwise
statement below is the faithful weakening of Theorem 1.9 to that range (bound
`1.745 * sqrt x` with `x` the upper endpoint, exactly as printed). It is stated
for `3 <= q <= 105`, which is inside the theorem's `1 <= q <= 10^5`; no stronger
constant or wider range is assumed anywhere.

The `psiAP` definition and the bridge lemmas `psiAP_nat` / `psiAP_nat_filter` are
provided by `ResearchSupport.Numerics.ApPsiBmor` and are reused here, so a
consumer only needs this single import.
-/
import Mathlib.NumberTheory.Chebyshev
import ResearchSupport.Numerics.ApPsiBmor

namespace ResearchSupport.Numerics

/-- Bennett-Martin-O'Bryant-Rechnitzer, Theorem 1.9 (psi part) on the pool's
small-modulus range: for `3 <= q <= 105`, `gcd(a, q) = 1`, `1 <= x <= 10^13`, and
`q <= 100 or x <= 10^12`, we have
`|psi(x; q, a) - x / phi(q)| <= 1.745 * sqrt(x)`.

Faithfulness: the paper's (1.18) gives `x_2(q) = 10^13` for `5 < q <= 100`
(q not 2 mod 4), `x_2(q) = 4*10^13` for `q in {3,4,5}`, and
`x_2(q) = 10^12` for `100 < q <= 10^4`; hence the disjunct
`q <= 100 or x <= 10^12` is exactly the region the theorem covers here, and the
pointwise form at `y = x` follows from the paper's `max_{1 <= y <= x}`. -/
axiom bmobr_thm1_9_blanket (q a : ℕ) (x : ℝ)
    (hq3 : 3 ≤ q) (hq105 : q ≤ 105) (ha : a.Coprime q)
    (hx1 : (1 : ℝ) ≤ x) (hx : x ≤ (10 : ℝ) ^ (13 : ℕ))
    (hqx : q ≤ 100 ∨ x ≤ (10 : ℝ) ^ (12 : ℕ)) :
    |psiAP x q a - x / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt x

end ResearchSupport.Numerics
