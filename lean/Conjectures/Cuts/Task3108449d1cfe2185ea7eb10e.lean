import Mathlib
import Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda
import Conjectures.Cuts.Task0bd618e7ccb28ef21fdf6501

theorem Conjectures.Cuts.Task3108449d1cfe2185ea7eb10e :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (15 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (17 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ∧ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 ≤ Real.log (Real.log x2) + x1 + 6836e-9 / Real.log x2 := by
  have hLower := Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda
  have hUpper := Conjectures.Cuts.Task0bd618e7ccb28ef21fdf6501
  dsimp only at hLower hUpper ⊢
  intro x hx _
  exact ⟨hLower x hx, hUpper x hx⟩
