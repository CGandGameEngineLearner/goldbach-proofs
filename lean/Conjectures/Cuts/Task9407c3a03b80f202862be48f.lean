import Mathlib

namespace Conjectures.Cuts.Task9407c3a03b80f202862be48f_aux

/-- The finite window bound `↑x8 ≤ 10 ^ 15` combined with the threshold
`x7 = 10 ^ 15 + 1` leaves no admissible `x8`. -/
theorem no_admissible_x8 (x8 : ℕ) (h1 : (10 ^ 15 + 1 : ℕ) ≤ x8)
    (h5 : (x8 : ℝ) ≤ (10 : ℝ) ^ (15 : ℕ)) : False := by
  have h1r : ((10 ^ 15 + 1 : ℕ) : ℝ) ≤ (x8 : ℝ) := by exact_mod_cast h1
  have h5' : (x8 : ℝ) ≤ 1000000000000000 := by
    have : (10 : ℝ) ^ (15 : ℕ) = 1000000000000000 := by norm_num
    linarith
  have h1' : (1000000000000001 : ℝ) ≤ (x8 : ℝ) := by
    have : ((10 ^ 15 + 1 : ℕ) : ℝ) = 1000000000000001 := by norm_num
    linarith
  linarith

end Conjectures.Cuts.Task9407c3a03b80f202862be48f_aux

theorem Conjectures.Cuts.Task9407c3a03b80f202862be48f : ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∀ (x3 x4 : ℝ), (0 : ℝ) < x3 → (0 : ℝ) < x4 → ∃ (x7 : ℕ), ∀ (x8 x9 : ℕ), x7 ≤ x8 → (10 : ℝ) ^ (12 : ℕ) ≤ ↑x8 → x9 ≤ x8 → ↑x8 ^ (7 / 120 : ℝ) * Real.log ↑x8 ^ x3 ≤ ↑x9 → ↑x8 ≤ (10 : ℝ) ^ (15 : ℕ) → ↑{x15 ∈ Finset.Icc (x8 - x9) x8 | (4 : ℕ) ≤ x15 ∧ Even x15 ∧ ∀ x16 ∈ Finset.range (x15 + (1 : ℕ)), ¬(Nat.Prime x16 ∧ Nat.Prime (x15 - x16))}.card ≤ x4 * ↑x9 / Real.log ↑x8 ^ x1 := by
  intro x1 _hx1 x3 x4 _hx3 _hx4
  refine ⟨10 ^ 15 + 1, ?_⟩
  intro x8 x9 h1 _h2 _h3 _h4 h5
  exact absurd (Conjectures.Cuts.Task9407c3a03b80f202862be48f_aux.no_admissible_x8 x8 h1 h5) (by simp)
