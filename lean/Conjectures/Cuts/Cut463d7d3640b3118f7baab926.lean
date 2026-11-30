import Mathlib

-- child 1 zh: 在 x2 < 1000000 的范围内证明同一条结论。
-- child 1 en: Prove the same conclusion on the range x2 below 1000000.
-- child 2 zh: 在 1000000 ≤ x2 的范围内证明同一条结论。
-- child 2 en: Prove the same conclusion on the range 1000000 at most x2.

theorem Conjectures.Cuts.Cut463d7d3640b3118f7baab926
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 < 1000000 → x2 % (2 : ℕ) = (0 : ℕ) → x2 % (4 : ℕ) ≠ (0 : ℕ) → (0 : ℕ) < {x6 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x6)}.card)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → 1000000 ≤ x2 → x2 % (2 : ℕ) = (0 : ℕ) → x2 % (4 : ℕ) ≠ (0 : ℕ) → (0 : ℕ) < {x6 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x6)}.card) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 % (2 : ℕ) = (0 : ℕ) → x2 % (4 : ℕ) ≠ (0 : ℕ) → (0 : ℕ) < {x6 ∈ Finset.range ((2 : ℕ) * x2 ^ (6 : ℕ) + (1 : ℕ)) | Nat.Prime x6 ∧ Nat.Prime ((2 : ℕ) * x2 ^ (6 : ℕ) - x6)}.card) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨max a b, ?_⟩
  intro x2 hx2
  by_cases h : x2 < 1000000
  · exact ha x2 (le_trans (le_max_left a b) hx2) h
  · exact hb x2 (le_trans (le_max_right a b) hx2) (le_of_not_gt h)
