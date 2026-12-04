import Mathlib

-- child 1 zh: 冻结的有界中心步长表示，附加次序 p ≤ q；与冻结命题真值相同。
-- child 1 en: The frozen bounded central-step representation with the extra ordering p ≤ q; equivalent in truth to the frozen statement.
-- child 2 zh: 同一表示但取相反次序 q ≤ p；与冻结命题真值相同。
-- child 2 en: Same representation with the reversed ordering q ≤ p; equivalent in truth to the frozen statement.

theorem Conjectures.Cuts.Cutb027aabbb9a4f31a8bc3a936
    (h₁ : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧ |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2 ∧ p ≤ q)
    (h₂ : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧ |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2 ∧ q ≤ p) :
    (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3*p ≤ 2*n ∧ 2*n ≤ 6*p ∧ |(p:ℤ)+(q:ℤ)-(n:ℤ)| ≤ 2) := by
  obtain ⟨N₀, hN₀⟩ := h₁
  refine ⟨N₀, ?_⟩
  intro n hn he
  obtain ⟨p, q, hp, hq, h1, h2, h3, hle⟩ := hN₀ n hn he
  exact ⟨p, q, hp, hq, h1, h2, h3⟩
