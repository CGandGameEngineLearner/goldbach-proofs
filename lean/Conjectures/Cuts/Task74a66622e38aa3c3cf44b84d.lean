import Mathlib

namespace Conjectures.Cuts.Task74a66622e38aa3c3cf44b84d_aux

lemma card_window_le (x5 x6 : ℕ) (hx6 : 2 ≤ x6) :
    {x10 ∈ Finset.Icc (x5 - x6) (x5 - x6 / (2 : ℕ)) |
      Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)),
        Nat.Prime x11 ∧ Nat.Prime (x10 - x11) ∧
          x11.dist (x10 - x11) ^ (4 : ℕ) ≤ x10 ^ (3 : ℕ)}.card ≤ x6 := by
  calc {x10 ∈ Finset.Icc (x5 - x6) (x5 - x6 / (2 : ℕ)) |
        Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)),
          Nat.Prime x11 ∧ Nat.Prime (x10 - x11) ∧
            x11.dist (x10 - x11) ^ (4 : ℕ) ≤ x10 ^ (3 : ℕ)}.card
      ≤ (Finset.Icc (x5 - x6) (x5 - x6 / (2 : ℕ))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = (x5 - x6 / (2 : ℕ)) + 1 - (x5 - x6) := Nat.card_Icc _ _
    _ ≤ x6 := by omega

end Conjectures.Cuts.Task74a66622e38aa3c3cf44b84d_aux

theorem Conjectures.Cuts.Task74a66622e38aa3c3cf44b84d :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ), (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ (x5 x6 : ℕ), x4 ≤ x5 → x6 ≤ x5 → (↑x5 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (↑x6 : ℝ) → (↑{x10 ∈ Finset.Icc (x5 - x6) (x5 - x6 / (2 : ℕ)) | Even x10 ∧ ¬∃ x11 ∈ Finset.range (x10 + (1 : ℕ)), Nat.Prime x11 ∧ Nat.Prime (x10 - x11) ∧ x11.dist (x10 - x11) ^ (4 : ℕ) ≤ x10 ^ (3 : ℕ)}.card : ℝ) ≤ x3 * (↑x6 : ℝ) / ((1 : ℝ) + Real.log (↑x5 : ℝ)) ^ (0 : ℕ) := by
  intro x1 hx1
  refine ⟨1, by norm_num, 2, ?_⟩
  intro x5 x6 hx4 hx56 h
  have hx5 : (2 : ℝ) ≤ (x5 : ℝ) := by exact_mod_cast hx4
  have he : (0 : ℝ) < 7 / 120 + x1 := by linarith
  have h2 : (1 : ℝ) < (2 : ℝ) ^ ((7 / 120 : ℝ) + x1) := Real.one_lt_rpow (by norm_num) he
  have h3 : (2 : ℝ) ^ ((7 / 120 : ℝ) + x1) ≤ (x5 : ℝ) ^ ((7 / 120 : ℝ) + x1) :=
    Real.rpow_le_rpow (by norm_num) hx5 (by linarith)
  have h6 : (1 : ℝ) < (x6 : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le h2 h3) h
  have hx6 : 2 ≤ x6 := by exact_mod_cast h6
  have hcard := Conjectures.Cuts.Task74a66622e38aa3c3cf44b84d_aux.card_window_le x5 x6 hx6
  simp only [pow_zero, div_one, one_mul]
  exact_mod_cast hcard
