import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 二倍区间内孪生素数对计数最终至少为 2X/(log X)^2。
-- child 1 en: The dyadic twin-pair count is eventually at least 2X/(log X)^2.
-- child 2 zh: 当 X≥3 时 X/(log X)^2 非负，故可把常数从 2 压到 1。
-- child 2 en: For X>=3 the quantity X/(log X)^2 is nonnegative, so the constant can be reduced from 2 to 1.

theorem Conjectures.Cuts.Cutab8ee553a6e3a3a32a674563
    (h₁ : ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      2 * (↑X / (Real.log ↑X) ^ (2 : ℕ)) ≤
        ↑{x5 ∈ Finset.Ioc X ((2 : ℕ) * X) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card)
    (h₂ : ∀ X : ℕ, 3 ≤ X → 0 ≤ ↑X / (Real.log ↑X) ^ (2 : ℕ)) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 →
      x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤
        ↑{x5 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) := by
  obtain ⟨N, hS⟩ := h₁
  refine ⟨1, by norm_num, max N 3, ?_⟩
  intro X hX
  have hNX : N ≤ X := by omega
  have h3X : 3 ≤ X := by omega
  have hnonneg := h₂ X h3X
  have hle : ↑X / (Real.log ↑X) ^ (2 : ℕ) ≤ 2 * (↑X / (Real.log ↑X) ^ (2 : ℕ)) := by linarith
  exact le_trans hle (hS X hNX)
