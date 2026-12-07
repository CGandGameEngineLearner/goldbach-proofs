import Mathlib

-- child 1 zh: 有界基段 —— 存在阈值，使 n 从该阈值到 12 的偶数仍满足同一 16/25 体积上界（有限范围）。
-- child 1 en: The bounded base segment — some threshold keeps the same 16/25 volume bound for the even n from that threshold up to 12 (a finite range).
-- child 2 zh: 尾部区间 —— 存在阈值，使所有不小于 12 的偶数仍满足同一 16/25 体积上界（解析主体）。
-- child 2 en: The tail segment — some threshold keeps the same 16/25 volume bound for every even n from 12 onward (the analytic core).

theorem Conjectures.Cuts.Cutdbeec12ab88aa8d9997f2db7
    (h₁ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → x6 ≤ (12 : ℕ) → Even x6 → (↑{x9 ∈ x3 x6 | Nat.Prime (x6 - x9)}.card : ℝ) ≤ (16 / 25 : ℝ) * x4 x6)
    (h₂ : have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → (12 : ℕ) ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | Nat.Prime (x6 - x9)}.card : ℝ) ≤ (16 / 25 : ℝ) * x4 x6) :
    (have x1 : ℕ → Finset ℕ := fun (x1 : ℕ) => Finset.Icc ((x1 + (2 : ℕ)) / (3 : ℕ)) ((2 : ℕ) * x1 / (3 : ℕ)); have x2 : ℕ → ℕ := fun (x2 : ℕ) => ⌊(↑x2 : ℝ) ^ (1 / 3 : ℝ)⌋₊; have x3 : ℕ → Finset ℕ := fun (x3 : ℕ) => {x4 ∈ x1 x3 | x2 x3 < x4.minFac ∧ Nat.Prime x4.minFac ∧ Nat.Prime (x4 / x4.minFac)}; have x4 : ℕ → ℝ := fun (x4 : ℕ) => (↑(x1 x4).card : ℝ) * (↑x4.totient : ℝ) / (↑x4 : ℝ) * ∏ x5 ∈ Finset.filter Nat.Prime (Finset.Icc (2 : ℕ) x4.sqrt) with ¬x5 ∣ x4, ((1 : ℝ) - (2 : ℝ) / (↑x5 : ℝ)); ∃ (x5 : ℕ), ∀ (x6 : ℕ), x5 ≤ x6 → Even x6 → (↑{x9 ∈ x3 x6 | Nat.Prime (x6 - x9)}.card : ℝ) ≤ (16 / 25 : ℝ) * x4 x6) := by
  classical
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨max a b, ?_⟩
  intro x6 hx6 hev
  have hleft : a ≤ x6 := le_trans (le_max_left a b) hx6
  have hright : b ≤ x6 := le_trans (le_max_right a b) hx6
  by_cases hcut : x6 ≤ 12
  · exact ha x6 hleft hcut hev
  · exact hb x6 hright (le_of_lt (Nat.lt_of_not_le hcut)) hev
