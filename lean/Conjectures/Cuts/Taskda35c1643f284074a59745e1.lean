import Mathlib
import Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda

theorem Conjectures.Cuts.Taskda35c1643f284074a59745e1 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (19 : ℕ) < x2 → Real.log x2 ≤ (136 : ℝ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / ↑x5 := by
  have h := Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda
  dsimp only at h ⊢
  intro x hx _
  exact h x ((by norm_num : (10 : ℝ) ^ 15 ≤ (10 : ℝ) ^ 19).trans_lt hx)
