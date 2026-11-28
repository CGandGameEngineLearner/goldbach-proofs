import Mathlib

-- child 1 zh: 有界基段 —— 存在阈值，使得 x2 从该阈值到 8 为止表示数仍然为正（有限核验）。
-- child 1 en: The bounded base segment — some threshold keeps the representation count positive for x2 from that threshold up to 8 (a finite check).
-- child 2 zh: 尾部区间 —— 存在阈值，使得所有超过 8 的 x2 表示数仍然为正（解析主体）。
-- child 2 en: The tail segment — some threshold keeps the representation count positive for every x2 above 8 (the analytic core).

theorem Conjectures.Cuts.Cutafb5d14ad6396635d368b417
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ 8 →
      (0 : ℕ) < {x4 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x4 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x4)}.card)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (8 : ℕ) < x2 →
      (0 : ℕ) < {x4 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x4 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x4)}.card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → (0 : ℕ) < {x4 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x4 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x4)}.card) := by
  classical
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨max a b, fun x2 hx => ?_⟩
  have hab : a ≤ x2 := le_trans (le_max_left a b) hx
  have hbb : b ≤ x2 := le_trans (le_max_right a b) hx
  by_cases hcut : x2 ≤ 8
  · exact ha x2 hab hcut
  · exact hb x2 hbb (Nat.lt_of_not_le hcut)
