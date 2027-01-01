import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.B11DeepDivisorCofactorWindow : (∀ n m a d q u b1 : ℕ, Even n → 4 ≤ n → m ≤ n → 1 ≤ d → d ≤ u → u < a → a ≤ b1 → u < q → d < a ∧ d + 1 ≤ a ∧ u + 1 ≤ a ∧ u + 1 ≤ q ∧ 2 * u + 2 ≤ a + q ∧ a ≤ b1 ∧ m ≤ n ∧ 1 ≤ d ∧ d ≤ u) := by
  intros
  first | (norm_num; done) | (linarith; done) | (ring; done) | (omega; done) | (positivity; done) | (field_simp; ring; done) | (field_simp; done) | (simp_all; done)
