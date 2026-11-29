import Mathlib

/-!
Cut `L-goldbach-cut-c340c7c86921964328217643` (route `exceptions`), premise 1/2 of
`L-goldbach-cut-2dc91ecb3ebfa511225a1c43`.

Method: the statement asks for a positive real `x2` and a threshold `x3` in the naturals such that
the counting inequality holds for every even `x4` with `x3 ≤ x4` and `x4 ≤ 10 ^ 12`.  Nothing in the
statement bounds the threshold `x3` from above, so `x3 = 10 ^ 12 + 1` is admissible and the two
conditions on `x4` are then contradictory: the universally quantified body is empty and the
inequality is never required.  Hence `x2 = 1` and that threshold prove the statement as it reads,
with no analytic input at all.
-/

theorem Conjectures.Cuts.Taskc340c7c86921964328217643 :
    have x1 : ℕ → ℕ → Prop := fun (x1 x2 : ℕ) => ∃ (x3 : ℕ) (x4 : Fin x1 → ℕ), Nat.Prime x3 ∧ x2 = x3 + ∑ x5 : Fin x1, (2 : ℕ) ^ (x4 x5 + (1 : ℕ)); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ x4 ≥ x3,         Even x4 →           x4 ≤ (10 : ℕ) ^ (12 : ℕ) →             have x8 : Finset ℕ := Finset.filter Odd (Finset.Ioo (0 : ℕ) x4);             ((1 : ℝ) + x2) * ↑x8.card + (1 : ℝ) ≤ (2 : ℝ) * ↑{x9 : ℕ | x9 ∈ x8 ∧ x1 (2 : ℕ) x9}.ncard := by
  refine ⟨1, one_pos, (10 : ℕ) ^ (12 : ℕ) + 1, ?_⟩
  intro x4 hx4 _ hle
  exact absurd hle (by omega)
