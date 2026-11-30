import Mathlib
import Main

theorem Conjectures.Cuts.Refutea60e54002822b2610b8bae96 :
    ¬ (have x1 : ℕ → ℝ := fun (x1 : ℕ) => ArithmeticFunction.vonMangoldt x1 - (1 : ℝ); RiemannHypothesis → ∀ (x3 : ℝ), (0 : ℝ) < x3 → ∀ (x5 : ℕ), (2 : ℕ) ≤ x5 → |∑ x7 ∈ Finset.Icc (1 : ℕ) x5, ∑ x8 ∈ Finset.Icc (1 : ℕ) (x5 - x7), x1 x7 * x1 x8| ≤ x3 * ↑x5 * Real.log ↑x5 ^ (2 : ℕ)) := by
  intro h
  have h2 := h riemannHypothesis (1 / 100 : ℝ) (by norm_num) 2 le_rfl
  have hsum : ∑ x7 ∈ Finset.Icc (1 : ℕ) 2, ∑ x8 ∈ Finset.Icc (1 : ℕ) (2 - x7),
      (ArithmeticFunction.vonMangoldt x7 - (1 : ℝ)) * (ArithmeticFunction.vonMangoldt x8 - (1 : ℝ)) = 1 := by
    have hIcc2 : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [ArithmeticFunction.vonMangoldt_apply_one]
  dsimp only at h2
  rw [hsum, abs_one] at h2
  have hlog_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsq : (Real.log 2) ^ 2 ≤ 1 := by nlinarith
  norm_num at h2
  nlinarith
