import Mathlib
import Conjectures.Cuts.Task283dc4fbbe560d4d0b76ac7f

theorem Conjectures.Cuts.Task684ba968e20e539e0c1358c7 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℕ), (0 : ℝ) < x3 ∧ ∀ (x5 : ℕ), x4 ≤ x5 → ↑{x7 ∈ Finset.Icc (x5 / (2 : ℕ) + (1 : ℕ)) ((3 : ℕ) * x5 / (4 : ℕ)) | (4 : ℕ) ≤ x7 ∧ Even x7 ∧ ¬∃ x8 ∈ Finset.range (x7 + (1 : ℕ)), Nat.Prime x8 ∧ Nat.Prime (x7 - x8)}.card ≤ x3 * ↑x5 ^ ((4 / 7 : ℝ) + x1) := by
  classical
  intro e he
  obtain ⟨C, N, hC, hbound⟩ := Conjectures.Cuts.Task283dc4fbbe560d4d0b76ac7f e he
  refine ⟨C, N, hC, ?_⟩
  intro X hX
  have hRight : (3 : ℕ) * X / 4 ≤ X := by omega
  refine le_trans ?_ (hbound X hX)
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hRight))
