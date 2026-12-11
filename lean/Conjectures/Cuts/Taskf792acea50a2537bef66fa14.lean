import Mathlib
import Conjectures.Goldbach.GrimmeltLogEndpoint

theorem Conjectures.Cuts.Taskf792acea50a2537bef66fa14 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → (2 : ℕ) * x7 ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → ↑{x13 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x13 ∧ Even x13 ∧ ∀ x14 ∈ Finset.range (x13 + (1 : ℕ)), ¬(Nat.Prime x14 ∧ Nat.Prime (x13 - x14))}.card ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1 := by
  have h := Conjectures.Goldbach.GrimmeltLogEndpoint
  intro a ha
  obtain ⟨b, c, hb, hc, n, hn⟩ := h a ha
  exact ⟨b, c, hb, hc, n, fun x y hx hy _ _ hw => hn x y hx hy hw⟩
