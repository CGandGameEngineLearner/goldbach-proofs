import Mathlib

theorem Conjectures.Goldbach.Gn56SolitaireFinalSitesCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 90 → a + b + c = 675 → b % 21 = 13 → c % 34 = 33 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 90 ∧ a + b + c = 675 ∧ b % 21 = 13 ∧ c % 34 = 33) := by
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
