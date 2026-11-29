import Mathlib

open scoped BigOperators

/-!
# `Conjectures.Cuts.Taskecdc971f4859496ef3539a43`

Combinatorial extraction of the minor-truncation route: a positive count of admissible pairs
`(p, a)` in the product `Finset.range (N + 1) × (Finset.range (N + 1)) ^ (Fin 5)` yields an
actual witness, i.e. primes `p`, `q` and an exponent vector `a : Fin 5 → ℕ` with

`N = p + q + ∑ i, 2 ^ (a i + 1)`.

The only subtlety is the truncated natural subtraction in the filtering predicate.  Writing
`S = ∑ i, 2 ^ (a i + 1)`, the predicate says `Nat.Prime (N - (p + S))`, and no prime is `0`
or `1`; hence `2 ≤ N - (p + S)`, which forces `p + S ≤ N` and therefore
`N = p + (N - (p + S)) + S`.  So the element of the finset given by `Finset.card_pos` is
already the required witness, with `q = N - (p + S)` and `a` the second component.

Self-contained: Mathlib only.  Adapted from the sibling cut proofs of this route
(`Conjectures.Cuts.Task54c09ddccbc2c387dd260b19`), which exhibit the finset element explicitly.
-/

theorem Conjectures.Cuts.Taskecdc971f4859496ef3539a43 :
    ∀ (x1 : ℕ), (0 : ℝ) < ↑{x2 ∈ (Finset.range (x1 + (1 : ℕ))).product (Fintype.piFinset fun (x2 : Fin (5 : ℕ)) => Finset.range (x1 + (1 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime (x1 - (x2.1 + ∑ x3 : Fin (5 : ℕ), (2 : ℕ) ^ (x2.2 x3 + (1 : ℕ))))}.card → ∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ ∃ (x5 : Fin (5 : ℕ) → ℕ), x1 = x3 + x4 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5 x6 + (1 : ℕ)) := by
  intro x1 hpos
  have hcard : 0 < {x2 ∈ (Finset.range (x1 + (1 : ℕ))).product (Fintype.piFinset fun (x2 : Fin (5 : ℕ)) => Finset.range (x1 + (1 : ℕ))) | Nat.Prime x2.1 ∧ Nat.Prime (x1 - (x2.1 + ∑ x3 : Fin (5 : ℕ), (2 : ℕ) ^ (x2.2 x3 + (1 : ℕ))))}.card :=
    Nat.cast_pos.mp hpos
  obtain ⟨x2, hx2⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter] at hx2
  obtain ⟨-, hp, hq⟩ := hx2
  refine ⟨x2.1, x1 - (x2.1 + ∑ x3 : Fin (5 : ℕ), (2 : ℕ) ^ (x2.2 x3 + (1 : ℕ))), hp, hq,
    x2.2, ?_⟩
  have hq2 : 2 ≤ x1 - (x2.1 + ∑ x3 : Fin (5 : ℕ), (2 : ℕ) ^ (x2.2 x3 + (1 : ℕ))) :=
    Nat.Prime.two_le hq
  omega
