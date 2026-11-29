import Mathlib

-- child 1 zh: 偶数 N ≡ 0 (mod 4) 的情形。
-- child 1 en: the case of even N with N ≡ 0 (mod 4).
-- child 2 zh: 偶数 N ≠ 0 (mod 4)，即 N ≡ 2 (mod 4) 的情形。
-- child 2 en: the case of even N with N ≠ 0 (mod 4), i.e. N ≡ 2 (mod 4).

theorem Conjectures.Cuts.Cut18330f63166248d49ae9c137
    (h₁ : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) →
      ∀ N : ℕ, 28 ≤ N → Even N → Nat.mod N 4 = 0 →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1)))
    (h₂ : (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) →
      ∀ N : ℕ, 28 ≤ N → Even N → ¬ Nat.mod N 4 = 0 →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) :
    ((∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
        1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
      (∀ n : ℕ, 4 ≤ n → n ≤ 4 * 10 ^ 18 → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q) →
      ∀ N : ℕ, 28 ≤ N → Even N →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ ∃ a : Fin 12 → ℕ, N = p + q + ∑ i : Fin 12, 2 ^ (a i + 1))) := by
  intro hA hB N h28 hEven
  by_cases h : Nat.mod N 4 = 0
  · exact h₁ hA hB N h28 hEven h
  · exact h₂ hA hB N h28 hEven h
