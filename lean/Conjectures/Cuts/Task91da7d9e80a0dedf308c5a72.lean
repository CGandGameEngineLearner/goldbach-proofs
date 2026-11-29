import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Task91da7d9e80a0dedf308c5a72`

Premise 2/3 of a cut of `L-goldbach-cut-beb0a2ac68700a43ff11315b`.

The bound `x1` is universally quantified but unused; the summand is the constant
`2 ^ (0 + 1) = 2` on the five-element index type `Fin 5`, so the finite sum is `5 * 2 = 10`.
A direct computation closes the goal, uniformly in `x1`.

Self-contained: Mathlib only.  Adapted from the sibling cut proof
`Conjectures.Cuts.Task6f8569f1f90ad6af7fc3d28f` (premise 3/3 of the same cut).
-/

theorem Conjectures.Cuts.Task91da7d9e80a0dedf308c5a72 :
    ∀ (x1 : ℕ), ∑ x2 : Fin (5 : ℕ), (2 : ℕ) ^ ((fun (x3 : Fin (5 : ℕ)) => (0 : ℕ)) x2 + (1 : ℕ)) = (10 : ℕ) := by
  intro _
  rw [Fin.sum_univ_five]
  norm_num
