import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Trusted numerical input: Bennett–Martin–O'Bryant–Rechnitzer, small-`x` range

Source: M. A. Bennett, G. Martin, K. O'Bryant, A. Rechnitzer,
"Explicit bounds for primes in arithmetic progressions",
Illinois J. Math. 62 (2018) 427–532, Theorem 1.2 (the "small x" theorem):
for integers `q`, `a` with `1 ≤ q ≤ 10^5` and `gcd(a,q) = 1`, and real
`x ≤ x_2(q)`, one has

  `max_{1 ≤ y ≤ x} |psi(y;q,a) - y/φ(q)| ≤ 1.745 * sqrt x`

and the same with `theta` in place of `psi` and constant `2.072`.
The thresholds `x_2(q)` are given by eq. (1.13) of the paper:

  `x_2(1) = 10^12`, `x_2(q) = x_2(q/2)` if `q ≡ 2 (mod 4)`,
  `x_2(q) = 4*10^13` if `q ∈ {3,4,5}`, `x_2(q) = 10^13` if `5 < q ≤ 100`,
  `x_2(q) = 10^12` if `100 < q ≤ 10^4`, `x_2(q) = 10^11` if `10^4 < q ≤ 10^5`,
  the last three for `q ≢ 2 (mod 4)`.

The single trusted inputs of this file are the two axioms below; everything
else is proved.
-/

open scoped BigOperators

namespace ResearchSupport.Numerics

/-- `psi(x;q,a) = sum_{n <= x, n = a (mod q)} Lambda(n)`, the paper's
`psi(x;q,a)` (BMOBR eq. (1.5)), as a function of the real variable `x`. -/
noncomputable def psiAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0

/-- `theta(x;q,a) = sum_{p <= x, p = a (mod q)} log p`. -/
noncomputable def thetaAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (Nat.floor x + 1),
    if n % q = a % q ∧ Nat.Prime n then Real.log (n : ℝ) else 0

/-- The threshold `x_2(q)` of BMOBR Theorem 1.2. -/
def xTwoNat (q : ℕ) : ℕ :=
  if q = 1 then 10 ^ 12
  else
    let q' := if q % 4 = 2 then q / 2 else q
    if q' = 3 ∨ q' = 4 ∨ q' = 5 then 4 * 10 ^ 13
    else if q' ≤ 100 then 10 ^ 13
    else if q' ≤ 10 ^ 4 then 10 ^ 12
    else 10 ^ 11

theorem xTwoNat_eq_one : xTwoNat 1 = 10 ^ 12 := by
  unfold xTwoNat
  rfl

/-- Every modulus `q ≤ 105` has `x_2(q) ≥ 10^12` (this is the range of the
free ψ/θ tasks currently on the desk). -/
theorem xTwoNat_ge_105 (q : ℕ) (h1 : 1 ≤ q) (h2 : q ≤ 105) :
    (10 : ℕ) ^ 12 ≤ xTwoNat q := by
  interval_cases q <;> decide

/-- For `5 < q ≤ 100` one has `x_2(q) ≥ 10^13`. -/
theorem xTwoNat_ge_1e13 (q : ℕ) (h6 : 6 ≤ q) (h100 : q ≤ 100) :
    (10 : ℕ) ^ 13 ≤ xTwoNat q := by
  interval_cases q <;> decide

/-- BMOBR Theorem 1.2, `psi` form: for `1 ≤ q ≤ 10^5`, `gcd(a,q)=1` and
`1 ≤ x ≤ x_2(q)`, `|psi(x;q,a) - x/φ(q)| ≤ 1.745 * sqrt x`. -/
axiom bmor_small_x_psi (q a : ℕ) (x : ℝ)
    (hq1 : 1 ≤ q) (hq5 : q ≤ 10 ^ 5) (ha : a.Coprime q)
    (hx1 : 1 ≤ x) (hx : x ≤ (xTwoNat q : ℝ)) :
    |psiAP x q a - x / (q.totient : ℝ)| ≤ 1.745 * Real.sqrt x

/-- BMOBR Theorem 1.2, `theta` form. -/
axiom bmor_small_x_theta (q a : ℕ) (x : ℝ)
    (hq1 : 1 ≤ q) (hq5 : q ≤ 10 ^ 5) (ha : a.Coprime q)
    (hx1 : 1 ≤ x) (hx : x ≤ (xTwoNat q : ℝ)) :
    |thetaAP x q a - x / (q.totient : ℝ)| ≤ 2.072 * Real.sqrt x

/-- The real-variable `psiAP` at a natural argument is exactly the pool's
filtered sum. -/
theorem psiAP_nat (q a n : ℕ) :
    psiAP (n : ℝ) q a =
      ∑ x ∈ Finset.range (n + 1),
        if x % q = a % q then ArithmeticFunction.vonMangoldt x else 0 := by
  unfold psiAP
  rw [Nat.floor_natCast]

/-- Filter form of `psiAP_nat`. -/
theorem psiAP_nat_filter (q a n : ℕ) :
    psiAP (n : ℝ) q a =
      ∑ x ∈ (Finset.range (n + 1)).filter (fun x => x % q = a % q),
        ArithmeticFunction.vonMangoldt x := by
  rw [psiAP_nat, Finset.sum_filter]

/-- The real-variable `thetaAP` at a natural argument is the pool's filtered
sum over primes. -/
theorem thetaAP_nat (q a n : ℕ) :
    thetaAP (n : ℝ) q a =
      ∑ x ∈ (Finset.range (n + 1)).filter (fun x => x % q = a % q ∧ Nat.Prime x),
        Real.log (x : ℝ) := by
  unfold thetaAP
  rw [Nat.floor_natCast, Finset.sum_filter]

end ResearchSupport.Numerics
