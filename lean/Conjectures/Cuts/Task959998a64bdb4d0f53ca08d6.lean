import Mathlib
import Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda

theorem Conjectures.Cuts.Task959998a64bdb4d0f53ca08d6 :
    have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x1) + (1 : ℝ) / ↑↑x1); ∀ (x2 : ℝ), (10 : ℝ) ^ (18 : ℕ) < x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x4 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 := by
  have h := Conjectures.Cuts.Task47d0aca2ea0a7c6a11464fda
  dsimp only at h ⊢
  intro x hx
  exact h x ((by norm_num : (10 : ℝ) ^ (15 : ℕ) ≤ (10 : ℝ) ^ (18 : ℕ)).trans_lt hx)
