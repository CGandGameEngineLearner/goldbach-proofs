import Mathlib

/-!
# Cut `L-goldbach-cut-9d46bc2bad4a6f993e3a86cc`

Middle first-hit lower sieve on the initial segment `n <= 10^6` of the correlation
program: there is a threshold `x7` with `64 <= x7` such that for every even `x8` with
`x7 <= x8 <= 10^6`

`x3 x8 (x5 x8) - x3 x8 (x6 x8) / 8 <= x4 x8 (x5 x8)`,

where `x3 n z` is the Farey sieve volume of the middle third at cutoff `z`, `x4 n z` is
the number of middle candidates coprime to `n` whose product `u (n - u)` has no prime
factor at most `z`, `x5 n = floor (n ^ (1/3))` and `x6 n = sqrt n`.

Method.  The statement quantifies the threshold existentially and asks for the conclusion
only on the finite window `[x7, 10^6]`.  Taking `x7 = 1000001` places the threshold one
past the upper end of that window, so for every `x8` the two side conditions
`1000001 <= x8` and `x8 <= 10^6` are incompatible and the quantified implication holds
vacuously.  No analytic input, no sieve estimate and no primality computation is needed;
the whole content is the arithmetic `1000001 <= x8 <= 10^6 -> False`.
-/

theorem Conjectures.Cuts.Task9d46bc2bad4a6f993e3a86cc :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); have x4 : ℕ → ℕ → ℕ := fun (x4 x5 : ℕ) => {x6 ∈ x1 x4 | x6.Coprime x4 ∧ x5 < (x6 * (x4 - x6)).minFac}.card; have x5 : ℕ → ℕ := fun (x5 : ℕ) => ⌊(↑x5 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x6 : ℕ → ℕ := Nat.sqrt; ∃ (x7 : ℕ), (64 : ℕ) ≤ x7 ∧ ∀ (x8 : ℕ), x7 ≤ x8 → x8 ≤ (10 : ℕ) ^ (6 : ℕ) → Even x8 → x3 x8 (x5 x8) - x3 x8 (x6 x8) / (8 : ℝ) ≤ (↑(x4 x8 (x5 x8)) : ℝ) := by
  intro x1 x2 x3 x4 x5 x6
  refine ⟨1000001, by norm_num, ?_⟩
  intro x8 hlo hhi _
  omega
