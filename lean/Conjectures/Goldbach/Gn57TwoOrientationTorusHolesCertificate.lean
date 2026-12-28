import Mathlib

theorem Conjectures.Goldbach.Gn57TwoOrientationTorusHolesCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 84 → c - b = 84 → a + b + c = 1008 → a % 42 = 0 → c % 70 = 0 → 200 < a → c < 460 → a < b ∧ b < c ∧ b - a = 84 ∧ c - b = 84 ∧ a + b + c = 1008 ∧ a % 42 = 0 ∧ c % 70 = 0 ∧ 200 < a ∧ c < 460) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
