import Mathlib

namespace Conjectures.Cuts.Task5087ccc61eab7ec4f5327df0_aux

private lemma vacuous (x1 : ℝ) (h1 : x1 ≤ 0) (h2 : Real.exp (100 : ℝ) < x1) : False := by
  have hp : (0 : ℝ) < Real.exp (100 : ℝ) := Real.exp_pos 100
  linarith

end Conjectures.Cuts.Task5087ccc61eab7ec4f5327df0_aux

theorem Conjectures.Cuts.Task5087ccc61eab7ec4f5327df0 :
    ∀ x1 ≤ (0 : ℝ), Real.exp (100 : ℝ) < x1 → Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) - 2964e-9 / Real.log x1 ≤ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ∧ ∑ x4 ∈ Finset.range ⌈x1⌉₊ with Nat.Prime x4, (1 : ℝ) / ↑x4 ≤ Real.log (Real.log x1) + (Real.eulerMascheroniConstant + ∑' (x4 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / ↑↑x4) + (1 : ℝ) / ↑↑x4)) + 6836e-9 / Real.log x1 := by
  intro x1 h1 h2
  exact (Conjectures.Cuts.Task5087ccc61eab7ec4f5327df0_aux.vacuous x1 h1 h2).elim
