import Mathlib

/-!
# Cut of `L-goldbach-cut-630f3d7105fcc77342e32b40`

For every `N > 1000` beyond a threshold the task asks for primes `p ≤ q` with
`p + q = 2 * N ^ 6`.

Two independent inputs are isolated.

* `h1` (analytic): for every sufficiently large `N > 1000` the number of primes `p` with
  `p ≤ 2 * N ^ 6 - p` and with `2 * N ^ 6 - p` also prime is positive.  This positivity of
  the ordered representation count is the circle-method input and is the true obstruction.
* `h2` (combinatorial): a positive ordered count yields the witness pair.  It only reads one
  member of a finite set and rewrites a natural-number equation.

The bridge converts positivity into the witness.  Both filters use decidable predicates.
-/

-- child 1 zh: 解析输入：每个充分大的 N > 1000 中，满足 p <= 2N^6 - p 且 2N^6 - p 也为素数的 p 的个数为正。
-- child 1 en: Analytic input: for every sufficiently large N > 1000 the number of primes p with p <= 2*N^6 - p and 2*N^6 - p also prime is positive.
-- child 2 zh: 组合提取：该有序计数为正时取出见证 p <= q 并核对 p + q = 2N^6。
-- child 2 en: Combinatorial extraction: a positive ordered count yields a witness pair p <= q with p + q = 2*N^6.

theorem Conjectures.Cuts.Cuta2136258dc524ff6652981f9
    (h1 : ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N → (1000 : ℕ) < N →
      0 < ({p ∈ Finset.range (2 * N ^ 6 + 1) |
        Nat.Prime p ∧ Nat.Prime (2 * N ^ 6 - p) ∧ p ≤ 2 * N ^ 6 - p}).card)
    (h2 : ∀ (N : ℕ), 0 < ({p ∈ Finset.range (2 * N ^ 6 + 1) |
        Nat.Prime p ∧ Nat.Prime (2 * N ^ 6 - p) ∧ p ≤ 2 * N ^ 6 - p}).card →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * N ^ 6 ∧ p ≤ q) :
    (∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N → (1000 : ℕ) < N →
      ∃ (p q : ℕ), Nat.Prime p ∧ Nat.Prime q ∧ p + q = (2 : ℕ) * N ^ (6 : ℕ) ∧ p ≤ q) := by
  classical
  obtain ⟨N₀, hN⟩ := h1
  exact ⟨N₀, fun N hN' h1000 => h2 N (hN N hN' h1000)⟩
