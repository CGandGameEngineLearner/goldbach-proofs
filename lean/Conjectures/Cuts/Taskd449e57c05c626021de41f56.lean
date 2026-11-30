import Mathlib
import Conjectures.Goldbach.GrimmeltLogEndpoint

theorem Conjectures.Cuts.Taskd449e57c05c626021de41f56 :
    ∀ (x1 : ℝ), (0 : ℝ) < x1 → ∃ (x3 : ℝ) (x4 : ℝ), (0 : ℝ) < x3 ∧ (0 : ℝ) < x4 ∧ ∃ (x5 : ℕ), ∀ (x6 x7 : ℕ), x5 ≤ x6 → x7 ≤ x6 → x7 ^ (2 : ℕ) ≤ x6 → ↑x6 ^ (7 / 120 : ℝ) * Real.log ↑x6 ^ x3 ≤ ↑x7 → ↑{x12 ∈ Finset.Icc (x6 - x7) x6 | (4 : ℕ) ≤ x12 ∧ Even x12 ∧ ∀ x13 ∈ Finset.range (x12 + (1 : ℕ)), ¬(Nat.Prime x13 ∧ Nat.Prime (x12 - x13))}.card ≤ x4 * ↑x7 / Real.log ↑x6 ^ x1 := by
  have h := Conjectures.Goldbach.GrimmeltLogEndpoint
  intro a ha
  obtain ⟨b, c, hb, hc, n, hn⟩ := h a ha
  exact ⟨b, c, hb, hc, n, fun x y hx hy _ hw => hn x y hx hy hw⟩
