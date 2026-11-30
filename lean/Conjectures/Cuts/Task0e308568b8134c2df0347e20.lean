import Mathlib
import Conjectures.Cuts.Taskb75b545d7940d82a39a60d3e

theorem Conjectures.Cuts.Task0e308568b8134c2df0347e20 :
    have x1 : ℝ := ∏' (x1 : ℕ), if Nat.Prime x1 ∧ (2 : ℕ) < x1 then (1 : ℝ) - (1 : ℝ) / ((↑x1 : ℝ) - (1 : ℝ)) ^ (2 : ℕ) else (1 : ℝ); ∃ (x2 : ℝ),   (0 : ℝ) < x2 ∧     ∃ (x3 : ℕ),       ∀ (x4 x5 x6 : ℕ),         x3 ≤ x4 →           Even x4 →             (2 : ℕ) * x5 ≤ x4 →               x5 + x6 ≤ x4 →                 (↑x4 : ℝ) ^ (817 / 1000 : ℝ) ≤ (↑x6 : ℝ) →                   (↑x4 : ℝ) ^ (697 / 800 : ℝ) ≤ (↑x6 : ℝ) →                     have x13 : Finset ℕ := {x13 ∈ Finset.Icc x5 (x5 + x6) | Nat.Prime x13 ∧ (2 : ℕ) ≤ x4 - x13 ∧ ∀ x14 ∈ (x4 - x13).primeFactors, x4 < x14 ^ (10 : ℕ)};                     have x14 : ℝ := ∏ x14 ∈ x4.primeFactors with (2 : ℕ) < x14, ((↑x14 : ℝ) - (1 : ℝ)) / ((↑x14 : ℝ) - (2 : ℝ));                     x2 * x1 * x14 * (↑x6 : ℝ) / Real.log (↑x4 : ℝ) ^ (2 : ℕ) ≤ (↑x13.card : ℝ) := by
  have premise := Conjectures.Cuts.Taskb75b545d7940d82a39a60d3e
  dsimp only at premise ⊢
  obtain ⟨c, hc, cutoff, hbound⟩ := premise
  refine ⟨c, hc, cutoff, ?_⟩
  intro n a H hn he hA hAH hH hLong
  exact hbound n a H hn he hA hAH hH (Or.inr hLong)
