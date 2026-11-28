import Mathlib

/-!
# Refutation of `L-goldbach-cut-21336e4a17e8657b17453fc5`

The frozen statement is

  ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ), x3 ≤ x4 → Even x4 →
    ∃ (x7 x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin 6 → ℕ),
      x4 = x7 + x8 + ∑ i : Fin 6, 2 ^ (x9 i + 1) ∧
      (↑(∑ i : Fin 6, 2 ^ (x9 i + 1)) : ℝ) ≤ (↑x4 : ℝ) ^ x1

The threshold `x3` does not occur in the conclusion, so `x3 = 0` is an admissible
witness for every `x4`; in particular the statement asserts the representation for
`x4 = 0`, which is even.  But each summand `2 ^ (x9 i + 1) ≥ 2`, so the six-term
power sum is at least `12`, and both primes are at least `2`, so the right-hand side
of the equation is at least `16 ≠ 0`.  Hence the statement is false (it fails for
every even `x4 < 16`).
-/

open scoped BigOperators

theorem not_task_21336e4a17e8657b17453fc5 :
    ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ), x3 ≤ x4 → Even x4 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (6 : ℕ) → ℕ), x4 = x7 + x8 + ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) ∧ (↑(∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1) := by
  intro h
  have heven : Even (0 : ℕ) := ⟨0, rfl⟩
  have hle : (0 : ℕ) ≤ 0 := le_refl 0
  have hpos : (0 : ℝ) < 1 := by norm_num
  -- instantiate the universal quantifiers at x1 = 1, x3 = x4 = 0
  have hh := h 1 hpos 0 0 hle heven
  obtain ⟨x7, x8, hp7, hp8, x9, heq, _⟩ := hh
  have h2 : 2 ≤ x7 := hp7.two_le
  have h3 : 2 ≤ x8 := hp8.two_le
  -- each of the six powers of two is at least 2
  have hsum : 12 ≤ ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) := by
    calc (12 : ℕ) = ∑ _x10 : Fin (6 : ℕ), 2 := by simp
      _ ≤ ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have h1 : (1 : ℕ) ≤ x9 i + 1 := by omega
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (x9 i + 1) := Nat.pow_le_pow_right (by norm_num) h1
  -- 0 = x7 + x8 + (≥ 12) is impossible
  omega

theorem Conjectures.Cuts.Refute9082aa0cc250e87e108f9fb5 : ¬ (∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℕ), x3 ≤ x4 → Even x4 → ∃ (x7 : ℕ) (x8 : ℕ), Nat.Prime x7 ∧ Nat.Prime x8 ∧ ∃ (x9 : Fin (6 : ℕ) → ℕ), x4 = x7 + x8 + ∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ)) ∧ (↑(∑ x10 : Fin (6 : ℕ), (2 : ℕ) ^ (x9 x10 + (1 : ℕ))) : ℝ) ≤ (↑x4 : ℝ) ^ x1) := by
  first
  | exact not_task_21336e4a17e8657b17453fc5
