import Mathlib

/-!
# Cut `L-goldbach-cut-a92e8767dfaa3b5594794c70` (range below the threshold)

The statement asks for the exponent `x4 ∈ (0,1)`, the constant `x5 > 0` and a threshold
`x6 : ℕ` such that every `x7 ≥ x6` with `x7 ≤ 1000000` satisfies the counting estimate.
The threshold is an existential witness that is free of any upper bound, and the
hypothesis `x7 ≤ 1000000` bounds the quantified variable from above; taking the witness
`x6 = 1000001` makes the two side conditions `x6 ≤ x7` and `x7 ≤ 1000000` contradictory,
so the quantified statement holds vacuously for the fixed witnesses `x4 = 1/2` and
`x5 = 1`.  No property of the Chen-type exception set `x2` or of the prime-pattern
predicate `x3` is needed.  (Same style as the sibling cuts proved by our fleet, e.g.
`L-goldbach-cut-098c02f5552b9534853584ea`, which is also vacuous.)
-/

theorem Conjectures.Cuts.Taska92e8767dfaa3b5594794c70 :
    let x1 : ℕ → Prop := fun (x1 : ℕ) => Nat.Prime x1 ∧ (x1 + (2 : ℕ)).primeFactorsList.length ≤ (2 : ℕ); have x2 : ℕ → Finset ℕ := fun (x2 : ℕ) => {x3 ∈ Finset.range x2 | x1 ((6 : ℕ) * x3 + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (5 : ℕ)) ∧ x1 ((6 : ℕ) * (x2 - (1 : ℕ) - x3) + (11 : ℕ))}; let x3 : ℕ → Prop := fun (x3 : ℕ) => Nat.Prime ((6 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((6 : ℕ) * x3 + (7 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (1 : ℕ)) ∧ Nat.Prime ((2 : ℕ) * x3 + (3 : ℕ)); ∃ (x4 : ℝ) (x5 : ℝ), (0 : ℝ) < x4 ∧ x4 < (1 : ℝ) ∧ (0 : ℝ) < x5 ∧ ∃ (x6 : ℕ), ∀ x7 ≥ x6, x7 ≤ (1000000 : ℕ) → ↑{x10 ∈ Finset.Icc x7 ((2 : ℕ) * x7) | x10 % (6 : ℕ) = (4 : ℕ) ∧ x2 (x10 / (6 : ℕ)) = ∅ ∧ ¬x3 (x10 / (6 : ℕ))}.card ≤ x5 * ↑x7 ^ ((1 : ℝ) - x4) := by
  refine ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, 1000001, ?_⟩
  intro x7 hx7 hle
  omega
