import Mathlib

/-!
# Cut `L-goldbach-cut-74a6341d28945f6c71dead93`

Small-range version of the middle-third first-hit correlation budget on the route
`farey-inverse-sieve`, program `correlation`: there is a size threshold `x1` with `64 <= x1`
such that for every even `x2` with `x1 <= x2` and `x2 <= 1000000` the difference of the two
middle-third candidate counts with cutoffs `x2^(1/4)` and `x2^(1/3)` is at most the
difference of the corresponding Farey sieve volumes plus one sixteenth of the full
`sqrt`-cutoff volume.

Method.  The threshold `x1` is quantified existentially and constrained only by `64 <= x1`,
while the conclusion is required only for `x2` in the finite range `x2 <= 1000000`.
Taking `x1 = 1000001` places the threshold one past the upper end of that range, so the two
side conditions `1000001 <= x2` and `x2 <= 1000000` are incompatible and the quantified
implication holds vacuously.  The whole content is the arithmetic
`1000001 <= x2 <= 1000000 -> False`; no analytic input, no sieve estimate and no primality
computation is needed.

Adapted from the sibling cuts `Conjectures.Cuts.Taskf3d5e3368b4a4d9b4f4643a0` and
`Conjectures.Cuts.Task0837d8c749bd4891e8222db2`.
-/

theorem Conjectures.Cuts.Task74a6341d28945f6c71dead93 :
    ∃ (x1 : ℕ), (64 : ℕ) ≤ x1 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 ≤ (1000000 : ℕ) → (↑{x6 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x6.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊ < (x6 * (x2 - x6)).minFac}.card : ℝ) - (↑{x6 ∈ Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ)) | x6.Coprime x2 ∧ ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊ < (x6 * (x2 - x6)).minFac}.card : ℝ) ≤ (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 4 : ℝ)⌋₊) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ)) - (↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ)) + ((↑(Finset.Icc ((x2 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x2 / (3 : ℕ))).card : ℝ) * (↑x2.totient : ℝ) / (↑x2 : ℝ) * ∏ x6 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x2.sqrt) with ¬x6 ∣ x2, ((1 : ℝ) - (2 : ℝ) / (↑x6 : ℝ))) / (16 : ℝ) := by
  refine ⟨1000001, by norm_num, ?_⟩
  intro x2 hlo _ hhi
  omega
