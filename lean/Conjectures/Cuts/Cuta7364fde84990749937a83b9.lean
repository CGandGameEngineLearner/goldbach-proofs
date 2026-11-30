import Mathlib

-- child 1 zh: 在 x2 < 1000000 的范围内证明同一条结论。
-- child 1 en: Prove the same conclusion on the range x2 below 1000000.
-- child 2 zh: 在 1000000 ≤ x2 的范围内证明同一条结论。
-- child 2 en: Prove the same conclusion on the range 1000000 at most x2.

theorem Conjectures.Cuts.Cuta7364fde84990749937a83b9
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 < 1000000 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ (0 : ℕ) ≤ x2)
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → 1000000 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ (0 : ℕ) ≤ x2) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (0 : ℕ) < {x5 ∈ (Finset.range (x2 + (1 : ℕ))).product (Fintype.piFinset fun (x5 : Fin (5 : ℕ)) => Finset.range (x2 + (1 : ℕ))) | Nat.Prime x5.1 ∧ Nat.Prime (x2 - (x5.1 + ∑ x6 : Fin (5 : ℕ), (2 : ℕ) ^ (x5.2 x6 + (1 : ℕ))))}.card ∧ (0 : ℕ) ≤ x2) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  refine ⟨max a b, ?_⟩
  intro x2 hx2
  by_cases h : x2 < 1000000
  · exact ha x2 (le_trans (le_max_left a b) hx2) h
  · exact hb x2 (le_trans (le_max_right a b) hx2) (le_of_not_gt h)
