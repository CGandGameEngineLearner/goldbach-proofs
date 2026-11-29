import Mathlib

/-!
# Cut of `L-joshi-abc-uniform-frey-upper`: the small range `x1 ≤ 6`

The cut asks for the Frey-type height bound for every `x1` with `x1 ≤ 6` and `7 ≤ x1`.
Those two hypotheses are contradictory, so no `x1` satisfies them and the statement holds
vacuously: the quantifier over `x6`, `x7` and the existential `x5` never have to be
produced.  No height machinery (in particular nothing from
`Conjectures.JoshiAbc.FreyHullTransfer`) is needed for this premise.

Adapted from the vacuous-cut arguments of the fleet proofs of
`L-joshi-abc-cut-adb7c778d69a458436d5ef44` and `L-joshi-abc-cut-35acfa07e80ef911d8f6aa32`.
-/

theorem Conjectures.Cuts.Task880cafce63b45ecf5a6f8d72 :
    ∀ x1 ≤ (6 : ℕ), Nat.Prime x1 → (7 : ℕ) ≤ x1 → ∃ (x5 : ℝ), ∀ (x6 x7 : ℕ), (0 : ℕ) < x6 → (0 : ℕ) < x7 → x6.Coprime x7 → (x6 * x7 * (x6 + x7)).primeFactors.prod id < x6 + x7 → Real.log ((16 : ℝ) * (↑x6 ^ (2 : ℕ) + ↑x6 * ↑x7 + ↑x7 ^ (2 : ℕ))) / (2 : ℝ) ≤ ((1 : ℝ) + (4 : ℝ) * ↑x1 / ((↑x1 - (3 : ℝ)) * (↑x1 + (1 : ℝ)))) * Real.log ↑((x6 * x7 * (x6 + x7)).primeFactors.prod id) + x5 := by
  intro x1 hle _hprime h7
  omega
