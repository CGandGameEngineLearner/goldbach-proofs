import Mathlib
import Conjectures.Cuts.Cut2a201ff060108e75f58d54de
import Conjectures.Cuts.Task68ae10901ae9b8052d76c810
import Conjectures.Cuts.Taskd5b873745d1f627b816d9ee4

theorem Conjectures.Cuts.Task16532aa2f1447a9534adc137 :
have x1 : ℕ → ℕ := fun (x1 : ℕ) => {x2 ∈ Finset.Icc (2 : ℕ) x1 | Nat.Prime x2 ∧ Nat.Prime (x1 - x2)}.card; ∃ (x2 : ℝ) (x3 : ℝ), (0 : ℝ) < x2 ∧ (0 : ℝ) < x3 ∧ ∃ (x4 : ℕ), ∀ x5 ≥ x4, Even x5 → ↑{x8 ∈ Finset.Ico (x5 / (2 : ℕ)) ((2 : ℕ) * x5) | Even x8 ∧ ↑(x1 x8) < x2 * ↑x5 / Real.log ↑x5 ^ (2 : ℕ)}.card ≤ x3 * ↑x5 ^ (37 / 50 : ℝ) := by
  exact Conjectures.Cuts.Cut2a201ff060108e75f58d54de
    Conjectures.Cuts.Task68ae10901ae9b8052d76c810
    Conjectures.Cuts.Taskd5b873745d1f627b816d9ee4
