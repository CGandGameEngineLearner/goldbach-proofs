import Mathlib

/-!
# `Conjectures.Cuts.Taska5b447bfe861e25399a191e7`

Premise of a cut of the route `minor-truncation` (program `correlation`).

The statement reads `∀ x1 ≤ (0 : ℝ), (1 / 2 : ℝ) < x1 → …`: the two side conditions on
the real exponent `x1` are contradictory, so the cut premise holds vacuously and none of the
representation-set content (the six binary sub-powers, the primality of `x8.1` and of the
complement, the truncation bound `(↑x5 : ℝ) ^ x1`) is ever needed.

Self-contained: Mathlib only.  Same reduction-by-vacuity as the sibling cut proofs
`Conjectures.Cuts.Task19f13556602d88c674bec49e` and `Conjectures.Cuts.Task696a317771887d6dbcbe5b3d`.
-/

theorem Conjectures.Cuts.Taska5b447bfe861e25399a191e7 :
    ∀ x1 ≤ (0 : ℝ), (1 / 2 : ℝ) < x1 → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → Even x5 → (0 : ℕ) < {x8 ∈ (Finset.range (x5 + (1 : ℕ))).product (Fintype.piFinset fun (x8 : Fin (6 : ℕ)) => Finset.range (x5 + (1 : ℕ))) | Nat.Prime x8.1 ∧ Nat.Prime (x5 - (x8.1 + ∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ)))) ∧ (↑(∑ x9 : Fin (6 : ℕ), (2 : ℕ) ^ (x8.2 x9 + (1 : ℕ))) : ℝ) ≤ (↑x5 : ℝ) ^ x1}.card := by
  intro x1 hx1 hx2
  linarith
