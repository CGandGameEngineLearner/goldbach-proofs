import Mathlib


-- child 1 zh:在有界参数区间 x2 ≤ 4096 上，父题结论成立（保留同一个存在量词 x1）。
-- child 1 en: On the bounded range x2 <= 4096 the parent conclusion holds (the same existential x1).
-- child 2 zh:在无界参数区间 4096 ≤ x2 上，父题结论成立（保留同一个存在量词 x1）。
-- child 2 en: On the unbounded range 4096 <= x2 the parent conclusion holds (the same existential x1).

theorem Conjectures.Cuts.Cutae70283c6d1447dfc476b425
    (h₁ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → x2 ≤ 4096 → (27 / 25 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑{x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5).minFac ∧ Nat.Prime ((x2 - x5) / (x2 - x5).minFac) ∧ x2 < (x2 - x5).minFac ^ (6 : ℕ)}.card : ℝ))
    (h₂ : ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → 4096 ≤ x2 → (27 / 25 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑{x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5).minFac ∧ Nat.Prime ((x2 - x5) / (x2 - x5).minFac) ∧ x2 < (x2 - x5).minFac ^ (6 : ℕ)}.card : ℝ)) :
    (∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → Even x2 → (27 / 25 : ℝ) * (((∏' (x5 : ℕ), if Nat.Prime x5 ∧ (2 : ℕ) < x5 then (1 : ℝ) - (1 : ℝ) / ((↑x5 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ)) * ∏ x5 ∈ x2.primeFactors with (2 : ℕ) < x5, ((↑x5 : ℝ) - (1 : ℝ)) / ((↑x5 : ℝ) - (2 : ℝ))) * (↑x2 : ℝ) / Real.log (↑x2 : ℝ) ^ (2 : ℕ)) ≤ (↑{x5 ∈ Finset.range (x2 + (1 : ℕ)) | Nat.Prime x5 ∧ x2 ≤ (4 : ℕ) * x5 ∧ (4 : ℕ) * x5 ≤ (3 : ℕ) * x2 ∧ Nat.Prime (x2 - x5).minFac ∧ Nat.Prime ((x2 - x5) / (x2 - x5).minFac) ∧ x2 < (x2 - x5).minFac ^ (6 : ℕ)}.card : ℝ)) := by
  obtain ⟨x1a, hPa⟩ := h₁
  obtain ⟨x1b, hPb⟩ := h₂
  refine ⟨max x1a x1b, ?_⟩
  intro x2 hx hEven
  by_cases hc : x2 ≤ 4096
  · exact hPa x2 (le_trans (le_max_left x1a x1b) hx) hEven hc
  · exact hPb x2 (le_trans (le_max_right x1a x1b) hx) hEven (Nat.le_of_lt (Nat.lt_of_not_le hc))
