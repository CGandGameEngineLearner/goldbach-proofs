import Mathlib

theorem Conjectures.Goldbach.AlpogeAquilaHighProductSeparatedGap : (∀ q t H : ℕ, q + H < t ∨ t + H < q → (H < t - q ∨ H < q - t) ∧ q ≠ t ∧ H + 1 ≤ max q t - min q t) := by
  intros; omega
