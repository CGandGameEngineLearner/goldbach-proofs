import Mathlib

-- premise 1 zh: 窗口计数为正：每个相对误差下的充分大 n 都使窗口内含模四余一的素数
-- premise 1 en: the counting form. Every sufficiently large n has a mod-four-one prime in the window.
theorem Conjectures.Cuts.Cutcc23d3386199116876284eb3
    (h1 : ∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 < (1 : ℝ) →
      ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 →
        (0 : ℕ) < ({x7 ∈ Finset.Icc (0 : ℕ) x5 | Nat.Prime x7 ∧ Nat.mod x7 (4 : ℕ) = (1 : ℕ) ∧ ((1 : ℝ) - x1) * ↑x5 ≤ ↑x7} : Finset ℕ).card)
    (h2 : ∀ (x1 : ℝ) (x5 : ℕ), (0 : ℝ) < x1 → x1 < (1 : ℝ) →
        (0 : ℕ) < ({x7 ∈ Finset.Icc (0 : ℕ) x5 | Nat.Prime x7 ∧ Nat.mod x7 (4 : ℕ) = (1 : ℕ) ∧ ((1 : ℝ) - x1) * ↑x5 ≤ ↑x7} : Finset ℕ).card →
        ∃ (x7 : ℕ), Nat.Prime x7 ∧
          (∃ (x8 : ℕ), x7 = (4 : ℕ) * x8 + (1 : ℕ)) ∧
          x7 ≤ x5 ∧ ((1 : ℝ) - x1) * ↑x5 ≤ ↑x7)
    : (∀ (x1 : ℝ), (0 : ℝ) < x1 → x1 < (1 : ℝ) → ∃ (x4 : ℕ), ∀ (x5 : ℕ), x4 ≤ x5 → ∃ (x7 : ℕ), Nat.Prime x7 ∧ (∃ (x8 : ℕ), x7 = (4 : ℕ) * x8 + (1 : ℕ)) ∧ x7 ≤ x5 ∧ ((1 : ℝ) - x1) * ↑x5 ≤ ↑x7) := by
  intro x1 hx1 hx2
  obtain ⟨x4, hx4⟩ := h1 x1 hx1 hx2
  refine ⟨x4, fun x5 hx5 => ?_⟩
  exact h2 x1 x5 hx1 hx2 (hx4 x5 hx5)
