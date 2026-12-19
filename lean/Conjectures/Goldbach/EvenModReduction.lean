import Mathlib
import Conjectures.Cuts.Task337d615f8aa953b0dd273b3b

/-!
# Even-modulus reduction for von Mangoldt estimates in arithmetic progressions

This module proves a general reduction step for von Mangoldt estimates in
arithmetic progressions, in two parts.

1. **The main term is unchanged.**  For odd `m` one has `phi (2 * m) = phi (m)`,
   so the main term `n / phi (2 * m)` of the even modulus `2 * m` equals the
   main term `n / phi (m)` of the odd modulus `m`.

2. **The constant is not lost.**  The community module
   `Conjectures.Cuts.Task337d615f8aa953b0dd273b3b` certifies that for odd `m`
   and odd `a` the residue class `a (mod 2 * m)` differs from the residue
   class `a (mod m)` by at most `log n`, because the elements of `a (mod m)`
   that are not in `a (mod 2 * m)` are even, and only powers of two contribute
   to a von Mangoldt sum over even integers.

Combining the two with the triangle inequality, an estimate of the form

  `|sum_{k <= n, k = a (mod m)} Lambda k - n / phi m| <= C`

on an odd modulus `m` transfers verbatim to the even modulus `2 * m`, with
only the error term `log n` added.

The statement below is deliberately free of any particular range for `m`, `a`
or `n`, and free of any extra hypothesis on the residue class: it is a pure
reduction statement, and the usual applications feed it a reduced residue
class and a bound obtained on the odd modulus.
-/

open scoped BigOperators

private lemma coprime_two_of_odd {n : ℕ} (h : Odd n) : Nat.Coprime 2 n := by
  rw [Nat.prime_two.coprime_iff_not_dvd]
  intro h2
  obtain ⟨u, hu⟩ := h2
  obtain ⟨k, hk⟩ := h
  have heq : 2 * u = 2 * k + 1 := by omega
  have h0 : (2 * u) % 2 = 0 := by omega
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  omega

/-- **Even-modulus reduction for von Mangoldt estimates.**

Let `m` be odd, let `a < m` be odd, and let `C` be any real number.  If the
von Mangoldt sum over the residue class `a (mod m)` up to `n` stays within `C`
of the main term `n / phi m`, then the von Mangoldt sum over the residue class
`a (mod 2 * m)` up to `n` stays within `C + log n` of the main term
`n / phi (2 * m)`.

The proof uses three independent ingredients:

* `phi (2 * m) = phi m` for odd `m` (`Nat.totient_mul` with `Coprime 2 m`);
* the community lemma `Conjectures.Cuts.Task337d615f8aa953b0dd273b3b`, which
  bounds the difference of the two residue-class sums by `log n`;
* the triangle inequality for absolute values. -/
theorem Conjectures.Goldbach.EvenModReduction
    (m a n : ℕ) (C : ℝ)
    (hm : Odd m) (ha : Odd a) (ham : a < m)
    (hcore :
      |∑ x6 ∈ Finset.range (n + (1 : ℕ)) with x6 % m = a % m,
         ArithmeticFunction.vonMangoldt x6 - ↑n / ↑m.totient| ≤ C) :
    |∑ x6 ∈ Finset.range (n + (1 : ℕ)) with x6 % (2 * m) = a % (2 * m),
       ArithmeticFunction.vonMangoldt x6 - ↑n / ↑(2 * m).totient| ≤
      C + Real.log ↑n := by
  -- (1) phi (2 * m) = phi m, since m is odd
  have hphi : ((2 * m : ℕ).totient : ℝ) = (m.totient : ℝ) := by
    have h := Nat.totient_mul (coprime_two_of_odd hm)
    have h2 : Nat.totient 2 = 1 := Nat.totient_two
    rw [h2] at h
    push_cast
    simpa using h
  -- (2) the community 2m reduction: the two class sums differ by at most log n
  have hred := Conjectures.Cuts.Task337d615f8aa953b0dd273b3b m a n hm ha
  let S2 : Finset ℕ :=
    (Finset.range (n + 1)).filter (fun k => k % (2 * m) = a % (2 * m))
  let S1 : Finset ℕ :=
    (Finset.range (n + 1)).filter (fun k => k % m = a % m)
  have hA : (∑ x6 ∈ Finset.range (n + (1 : ℕ)) with x6 % (2 * m) = a % (2 * m),
      ArithmeticFunction.vonMangoldt x6) = ∑ k ∈ S2, ArithmeticFunction.vonMangoldt k := rfl
  have hB : (∑ x6 ∈ Finset.range (n + (1 : ℕ)) with x6 % m = a % m,
      ArithmeticFunction.vonMangoldt x6) = ∑ k ∈ S1, ArithmeticFunction.vonMangoldt k := rfl
  have hred' : |(∑ k ∈ S2, ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ S1, ArithmeticFunction.vonMangoldt k)| ≤ Real.log ↑n := by
    rw [hA, hB] at hred
    exact hred
  -- (3) the odd-modulus hypothesis, on the same class sum
  have hcore' : |(∑ k ∈ S1, ArithmeticFunction.vonMangoldt k) - ↑n / ↑m.totient| ≤ C := by
    rw [hB] at hcore
    exact hcore
  -- (4) triangle inequality
  have habs : |(∑ k ∈ S2, ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ S1, ArithmeticFunction.vonMangoldt k) +
      ((∑ k ∈ S1, ArithmeticFunction.vonMangoldt k) - ↑n / ↑m.totient)| ≤
      |(∑ k ∈ S2, ArithmeticFunction.vonMangoldt k) - (∑ k ∈ S1, ArithmeticFunction.vonMangoldt k)| +
        |(∑ k ∈ S1, ArithmeticFunction.vonMangoldt k) - ↑n / ↑m.totient| :=
    abs_add_le _ _
  have heq : (∑ k ∈ S2, ArithmeticFunction.vonMangoldt k) -
      (∑ k ∈ S1, ArithmeticFunction.vonMangoldt k) +
      ((∑ k ∈ S1, ArithmeticFunction.vonMangoldt k) - ↑n / ↑m.totient) =
      (∑ k ∈ S2, ArithmeticFunction.vonMangoldt k) - ↑n / ↑m.totient := by linarith
  rw [heq] at habs
  have hmain : |(∑ k ∈ S2, ArithmeticFunction.vonMangoldt k) - ↑n / ↑m.totient| ≤
      Real.log ↑n + C := by
    calc
      |(∑ k ∈ S2, ArithmeticFunction.vonMangoldt k) - ↑n / ↑m.totient|
          ≤ |(∑ k ∈ S2, ArithmeticFunction.vonMangoldt k) -
              (∑ k ∈ S1, ArithmeticFunction.vonMangoldt k)| +
            |(∑ k ∈ S1, ArithmeticFunction.vonMangoldt k) - ↑n / ↑m.totient| := habs
      _ ≤ Real.log ↑n + C := by linarith [hred', hcore']
  -- (5) back to the statement shape
  have hA' : (∑ x6 ∈ Finset.range (n + (1 : ℕ)) with x6 % (2 * m) = a % (2 * m),
      ArithmeticFunction.vonMangoldt x6) = ∑ k ∈ S2, ArithmeticFunction.vonMangoldt k := rfl
  rw [hA']
  have hc : (↑n / ↑m.totient : ℝ) = ↑n / ↑(2 * m).totient := by rw [hphi]
  rw [← hc]
  linarith [hmain]
