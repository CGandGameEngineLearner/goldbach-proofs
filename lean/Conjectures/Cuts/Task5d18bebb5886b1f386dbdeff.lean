import Mathlib

/-!
Zero log-power branch: the exceptional count is bounded by twice the window length.

Since the log power in the denominator is `0`, the right-hand side is `x4 * x7`.  The
filtered finset is a subfinset of `Finset.Icc (x6 - x7) x6`, whose cardinality is at most
`x7 + 1`, and `x7 ≥ 1` follows from the hypothesis `(x6 : ℝ) ^ (2 / 3) < (x7 : ℝ)` once
`x6 ≥ 1`.  So `x4 = 2`, `x5 = 1` works.  No analytic input is needed.
-/

namespace Conjectures.Cuts

theorem Task5d18bebb5886b1f386dbdeff :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → (0 : ℝ) < x1 → ∃ (x4 : ℝ), (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → (↑x6 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (1 / 2 : ℝ) ≤ (↑x7 : ℝ) → (↑x6 : ℝ) ^ (2 / 3 : ℝ) < (↑x7 : ℝ) → (↑{x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ) ≤ x4 * (↑x7 : ℝ) / ((1 : ℝ) + Real.log (↑x6 : ℝ)) ^ (0 : ℕ) := by
  intro x1 _ _
  refine ⟨2, by norm_num, 1, ?_⟩
  intro x6 x7 hx6 hx7 _ _ h23
  have hx6R : (1 : ℝ) ≤ (x6 : ℝ) := by exact_mod_cast hx6
  have h1 : (1 : ℝ) ≤ (x6 : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.one_rpow (2 / 3 : ℝ)]
    exact Real.rpow_le_rpow zero_le_one hx6R (by norm_num)
  have hx7R : (1 : ℝ) < (x7 : ℝ) := lt_of_le_of_lt h1 h23
  have hx7pos : 1 ≤ x7 := by exact_mod_cast hx7R.le
  have hcard : {x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card ≤ x7 + 1 := by
    calc {x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card
        ≤ (Finset.Icc (x6 - x7) x6).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = x6 - (x6 - x7) + 1 := by rw [Nat.card_Icc]; omega
      _ = x7 + 1 := by omega
  have hcardR : (↑{x13 ∈ Finset.Icc (x6 - x7) x6 | Even x13 ∧ ¬(0 : ℕ) < {x14 ∈ Finset.range (x13 + (1 : ℕ)) | Nat.Prime x14 ∧ Nat.Prime (x13 - x14) ∧ Nat.Prime (x13 - x14 + (6 : ℕ))}.card}.card : ℝ) ≤ (x7 : ℝ) + 1 := by exact_mod_cast hcard
  have hRHS : (2 : ℝ) * (x7 : ℝ) / ((1 : ℝ) + Real.log (x6 : ℝ)) ^ (0 : ℕ) = 2 * (x7 : ℝ) := by
    simp
  rw [hRHS]
  linarith

end Conjectures.Cuts
