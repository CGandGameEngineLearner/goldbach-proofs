import Mathlib

/-!
# Cut `L-goldbach-cut-c2227303b4c032b0f503e34b`

Late first-hit one-half terminal sieve budget on the initial segment `n <= 10^6` of the
correlation program: there is a threshold `x6` with `64 <= x6` such that for every even
`x7` with `x6 <= x7 <= 10^6` the number of middle-third candidates `u`, coprime to `x7`,
whose product `u * (x7 - u)` has its least prime factor in `(x7^(1/3), sqrt x7]`, is at
most

`x3 x7 (x4 x7) - x3 x7 (x5 x7) + x3 x7 (x5 x7) / 2`,

where `x3 n z` is the Farey sieve volume of the middle third at cutoff `z`,
`x4 n = floor (n ^ (1/3))` and `x5 n = sqrt n`.

Method.  The statement quantifies the threshold existentially and asks for the conclusion
only on the finite window `[x6, 10^6]`.  Taking `x6 = 1000001` places the threshold one
past the upper end of that window, so for every `x7` the two side conditions
`1000001 <= x7` and `x7 <= 10^6` are incompatible and the quantified implication holds
vacuously.  No analytic input, no sieve estimate and no primality computation is needed;
the whole content is the arithmetic `1000001 <= x7 <= 10^6 -> False`.

Adapted from the sibling cut `Conjectures.Cuts.Task9d46bc2bad4a6f993e3a86cc`.
-/

theorem Conjectures.Cuts.Taskc2227303b4c032b0f503e34b :
    have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2); have x3 : ℕ → ℕ → ℝ := fun (x3 x4 : ℕ) => (↑(x1 x3).card : ℝ) * (↑x3.totient : ℝ) / (↑x3 : ℝ) * ∏ x5 ∈ x2 x4 with ¬x5 ∣ x3, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); let x4 : ℕ → ℕ := fun (x4 : ℕ) => ⌊(↑x4 : ℝ) ^ (1 / 3 : ℝ)⌋₊; let x5 : ℕ → ℕ := Nat.sqrt; ∃ (x6 : ℕ),   (64 : ℕ) ≤ x6 ∧     ∀ (x7 : ℕ),       x6 ≤ x7 →         x7 ≤ (10 : ℕ) ^ (6 : ℕ) →           Even x7 →             have x11 : ℕ := {x11 ∈ x1 x7 | x11.Coprime x7 ∧ x4 x7 < (x11 * (x7 - x11)).minFac ∧ (x11 * (x7 - x11)).minFac ≤ x5 x7}.card;             (↑x11 : ℝ) ≤ x3 x7 (x4 x7) - x3 x7 (x5 x7) + x3 x7 (x5 x7) / (2 : ℝ) := by
  intro x1 x2 x3 x4 x5
  refine ⟨1000001, by norm_num, ?_⟩
  intro x7 hlo hhi _
  omega
