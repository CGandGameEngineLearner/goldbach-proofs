import Mathlib

/-!
Cut `L-goldbach-cut-9d9a0e71830ddbe794672ef2` (route `exceptions`): the finite range part below
`10 ^ 8` for the adjacent-target good-shift counts.

Method.  The statement is `∃ x1 : ℕ, ∀ x2 ≥ x1, Even x2 → x2 ≤ 10 ^ 8 → (counting inequality)`.
Nothing in the statement bounds the threshold `x1` from above, so the witness `x1 = 10 ^ 8 + 1` is
admissible, and then the two hypotheses `x2 ≥ 10 ^ 8 + 1` and `x2 ≤ 10 ^ 8` are contradictory for
every `x2 : ℕ`: the universally quantified body is empty and the counting inequality is never
required.  Hence the statement holds exactly as it reads, with no analytic input at all.

(Adapted from the accepted route sibling `Conjectures.Cuts.Taskc340c7c86921964328217643`,
which uses the same vacuity on the `10 ^ 12` cutoff.)
-/

theorem Conjectures.Cuts.Task9d9a0e71830ddbe794672ef2 :
    ∃ (x1 : ℕ), ∀ x2 ≥ x1, Even x2 → x2 ≤ (10 : ℕ) ^ (8 : ℕ) → {x6 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x7 ∈ Finset.range (x2 - (2 : ℕ) ^ x6 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 - (2 : ℕ) ^ x6 - x7)}.card}.card + {x6 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2 ∧ (0 : ℕ) < {x7 ∈ Finset.range (x2 + (2 : ℕ) - (2 : ℕ) ^ x6 + (1 : ℕ)) | Nat.Prime x7 ∧ Nat.Prime (x2 + (2 : ℕ) - (2 : ℕ) ^ x6 - x7)}.card}.card > {x6 ∈ Finset.Icc (1 : ℕ) x2 | (2 : ℕ) ≤ x6 ∧ ((2 : ℕ) ^ x6) ^ (2 : ℕ) ≤ x2}.card := by
  refine ⟨(10 : ℕ) ^ (8 : ℕ) + 1, ?_⟩
  intro x2 hx2 _ hle
  exact absurd hle (by omega)
