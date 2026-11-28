import Mathlib

-- Cut of L-goldbach-dyadic-exception-little-o-sqrt.
-- child 1 zh: 初段 X ≤ 10^12 上的 o(√X) 例外集界（无阈值，纯有限范围验证）。
-- child 1 en: The o(sqrt X) exceptional-set bound on the initial segment X <= 10^12, with no threshold (finite-range verification).
-- child 2 zh: 尾段 X > 10^12 上的同一界，保留阈值 X₀：解析估计真正起作用的部分。
-- child 2 en: The same bound on the tail X > 10^12, keeping the threshold X0: the range the analytic input must cover.
-- The first premise covers the whole finite range X <= (10:ℕ)^12 with no threshold at all; the second keeps the
-- frozen threshold and covers only the tail X > (10:ℕ)^12. Their domains are disjoint and cover every admissible
-- X, so a case split on X <= (10:ℕ)^12 recovers the frozen statement. The finite premise is strictly stronger
-- than the frozen statement on its range, so the pair is a genuine reduction and neither premise alone suffices.

theorem Conjectures.Cuts.Cut970bfdcab240a80fbd2b93fc
    (h₁ : let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ ε : ℝ, 0 < ε → ∀ X : ℕ, X ≤ (10:ℕ)^12 → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ))
    (h₂ : let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (10:ℕ)^12 < X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ)) :
    (let bad := fun n : ℕ => 4 ≤ n ∧ Even n ∧ ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n; ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ((@Finset.filter ℕ bad (Classical.decPred bad) (Finset.Ioc X (2*X))).card : ℝ) ≤ ε * Real.sqrt (X : ℝ)) := by
  try dsimp only
  intro ε hε
  obtain ⟨Nw, htail⟩ := h₂ ε hε
  refine ⟨Nw, ?_⟩
  intro x hbound
  by_cases hle : x ≤ (10:ℕ)^12
  · exact h₁ ε hε x hle
  · exact htail x hbound (by omega)
