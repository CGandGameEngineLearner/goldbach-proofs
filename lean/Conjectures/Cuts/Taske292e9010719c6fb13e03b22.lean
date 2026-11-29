import Mathlib

/-!
# Cut `L-goldbach-cut-e292e9010719c6fb13e03b22`

Small range of the correlation program on the route `farey-inverse-sieve`: there is a
threshold `x1` such that for every even `x2` with `x1 <= x2 <= 20` the Farey-sieve mass
`(27/25) * (prod * prod) * x2 / (log x2)^2` is at most the number of prime `x6` in the
range `range (x2+1)` with `x2 <= 4 x6 <= 3 x2` whose complement `x2 - x6` is a prime or a
product of two primes with least factor above `x2^(1/6)`.

Method.  The threshold is quantified existentially and the conclusion is only required on
the finite window `[x1, 20]`.  Taking `x1 = 21` places the threshold one past the upper end
of that window, so for every `x2` the two side conditions `21 <= x2` and `x2 <= 20` are
incompatible and the quantified implication holds vacuously.  No analytic input, no sieve
estimate and no primality computation is needed; the whole content is the arithmetic
`21 <= x2 <= 20 -> False`.

Adapted from the sibling cut `Conjectures.Cuts.Task9d46bc2bad4a6f993e3a86cc`.
-/

theorem Conjectures.Cuts.Taske292e9010719c6fb13e03b22 :
    ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (20 : ℕ) → Even x2 → (27 / 25 : ℝ) * (((∏' (x6 : ℕ), if Nat.Prime x6 ∧ (2 : ℕ) < x6 then (1 : ℝ) - (1 : ℝ) / (↑x6 - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x6 ∈ x2.primeFactors with (2 : ℕ) < x6, (↑x6 - (1 : ℝ)) / (↑x6 - (2 : ℝ))) * ↑x2 / Real.log ↑x2 ^ (2 : ℕ)) ≤ ↑{x6 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x6 ∧ x2 ≤ (4 : ℕ) * x6 ∧ (4 : ℕ) * x6 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x6).minFac ∧ Nat.Prime ((x2 - x6) / (x2 - x6).minFac) ∧ x2 < (x2 - x6).minFac ^ (6 : ℕ)}.card := by
  refine ⟨21, ?_⟩
  intro x2 hlo hhi _
  omega
