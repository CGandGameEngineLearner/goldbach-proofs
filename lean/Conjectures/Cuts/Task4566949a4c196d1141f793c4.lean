import Mathlib

/-!
Cut `L-goldbach-cut-4566949a4c196d1141f793c4`: premise 1/2 of `L-goldbach-cut-3e8fec3af7ee37ad032e7d14`.

The statement fixes a base `x1 >= 2` and a digit set `x3` of at least two digits, and asks for a
constant `x6 > 0` such that for every exponent `x7 <= 2` and every `0 < x9 < 1` the number of
exceptions inside the upper-half digital slice is at most `x6 * (1 + #(slice)) ^ (1 - x9)`.

Method (adapted from the fleet proof of the sibling cut `L-goldbach-cut-ecb419499134da1ee44010ac`).
The exponent is bounded by `2`, so the whole slice lives in `[0, x1 ^ 2)` and the exception set, being
a sub-filter of the slice, has at most `x1 ^ 2` elements.  Since `1 - x9 > 0` and the base
`1 + #(slice) >= 1`, the power on the right is at least `1`, so `x6 = x1 ^ 2` works.  The digit
condition, the parity condition and the Goldbach condition on the elements are never inspected.

Self-contained: Mathlib only.
-/

namespace Conjectures.Cuts.Task4566949a4c196d1141f793c4_aux

end Conjectures.Cuts.Task4566949a4c196d1141f793c4_aux

theorem Conjectures.Cuts.Task4566949a4c196d1141f793c4 :
    ∀ (x1 : ℕ), (2 : ℕ) ≤ x1 → ∀ x3 ⊆ Finset.range x1, (2 : ℕ) ≤ x3.card → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ x7 ≤ (2 : ℕ), ∀ (x9 : ℝ), (0 : ℝ) < x9 → x9 < (1 : ℝ) → ↑{x12 ∈ {x12 ∈ Finset.Ico (x1 ^ x7 / (2 : ℕ)) (x1 ^ x7) | ∀ x13 < x7, x12 / x1 ^ x13 % x1 ∈ x3} | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ x13 ^ (2 : ℕ) ≤ x12}.card ≤ x6 * ((1 : ℝ) + ↑{x12 ∈ Finset.Ico (x1 ^ x7 / (2 : ℕ)) (x1 ^ x7) | ∀ x13 < x7, x12 / x1 ^ x13 % x1 ∈ x3}.card) ^ ((1 : ℝ) - x9) := by
  intro x1 hx1 x3 _ _
  refine ⟨((x1 : ℝ) ^ 2), by positivity, ?_⟩
  intro x7 hx7 x9 _ hx9
  set A := {x12 ∈ Finset.Ico (x1 ^ x7 / (2 : ℕ)) (x1 ^ x7) | ∀ x13 < x7, x12 / x1 ^ x13 % x1 ∈ x3}
  set E := {x12 ∈ A | Even x12 ∧ ¬∃ x13 ∈ Finset.range (x12 + (1 : ℕ)), Nat.Prime x13 ∧ Nat.Prime (x12 - x13) ∧ x13 ^ (2 : ℕ) ≤ x12}
  have hE : E.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hA : A.card ≤ x1 ^ 2 := by
    calc A.card ≤ (Finset.Ico (x1 ^ x7 / (2 : ℕ)) (x1 ^ x7)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = x1 ^ x7 - x1 ^ x7 / 2 := Nat.card_Ico _ _
      _ ≤ x1 ^ x7 := Nat.sub_le _ _
      _ ≤ x1 ^ 2 := Nat.pow_le_pow_right (by omega) hx7
  have hcard : E.card ≤ x1 ^ 2 := by omega
  have hcast : ((E.card : ℕ) : ℝ) ≤ ((x1 ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard
  have hsq : ((x1 ^ 2 : ℕ) : ℝ) = ((x1 : ℝ) ^ 2) := by push_cast; ring
  rw [hsq] at hcast
  have hbase : (1 : ℝ) ≤ 1 + ((A.card : ℕ) : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hrpow : (1 : ℝ) ≤ (1 + ((A.card : ℕ) : ℝ)) ^ ((1 : ℝ) - x9) :=
    Real.one_le_rpow hbase (by linarith)
  have hmul : ((x1 : ℝ) ^ 2) ≤ ((x1 : ℝ) ^ 2) * (1 + ((A.card : ℕ) : ℝ)) ^ ((1 : ℝ) - x9) := by
    simpa using mul_le_mul_of_nonneg_left hrpow (sq_nonneg (x1 : ℝ))
  linarith
