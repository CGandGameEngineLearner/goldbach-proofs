import Mathlib
import Conjectures.TwinPrimes.SharpWindowContamination

-- child 1 zh: 二倍区间内孪生素数对计数最终至少为 2X/(log X)^2。
-- child 1 en: The dyadic twin-pair count is eventually at least 2X/(log X)^2.
-- child 2 zh: 对任意 c≥1 与 X≥3，X/(log X)^2 不超过它的 c 倍。
-- child 2 en: For every c>=1 and X>=3, X/(log X)^2 is at most c times itself.

theorem Conjectures.Cuts.Cutab8ee553a6e3a3a32a674563
    (h₁ : ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      2 * (↑X / (Real.log ↑X) ^ (2 : ℕ)) ≤
        ↑{x5 ∈ Finset.Ioc X ((2 : ℕ) * X) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card)
    (h₂ : ∀ (c : ℝ), 1 ≤ c → ∀ X : ℕ, 3 ≤ X →
      ↑X / (Real.log ↑X) ^ (2 : ℕ) ≤ c * (↑X / (Real.log ↑X) ^ (2 : ℕ))) :
    (∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ (x3 : ℕ), x2 ≤ x3 →
      x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤
        ↑{x5 ∈ Finset.Ioc x3 ((2 : ℕ) * x3) | Nat.Prime x5 ∧ Nat.Prime (x5 + (2 : ℕ))}.card) := by
  obtain ⟨N, hS⟩ := h₁
  refine ⟨1, by norm_num, max N 3, ?_⟩
  intro X hX
  have hNX : N ≤ X := by omega
  have h3X : 3 ≤ X := by omega
  have hle := h₂ 2 (by norm_num) X h3X
  exact le_trans hle (hS X hNX)
