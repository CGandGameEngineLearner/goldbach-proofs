import Mathlib

/-!
Finite-range cut of the binary-shift cross-band overlap lower bound.

The formal statement existentially quantifies the threshold `x2` and then quantifies over
`x3` with the two hypotheses `Max.max x2 3 ≤ x3` and `x3 ≤ 1000000`.  Taking the witness
`x2 = 1000001` makes these two hypotheses incompatible, so the universally quantified body is
vacuous and `x1 = 1` serves as the positive constant.  No analytic input is needed.
-/

namespace Conjectures.Cuts

theorem Task830798f6347018537dedc329 :
    ∃ (x1 : ℝ), (0 : ℝ) < x1 ∧ ∃ (x2 : ℕ), ∀ x3 ≥ Max.max x2 (3 : ℕ), x3 ≤ (1000000 : ℕ) → ∀ x6 ∈ Finset.Icc (1 : ℕ) (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ)), ∀ x8 ∈ Finset.Icc (Nat.log (2 : ℕ) x3 / (2 : ℕ) / (2 : ℕ) + (1 : ℕ)) (Nat.log (2 : ℕ) x3 / (2 : ℕ)), x1 * ↑x3 / Real.log ↑x3 ^ (2 : ℕ) ≤ ↑{x10 ∈ Finset.Ico x3 ((2 : ℕ) * x3) | Nat.Prime (x10 - (2 : ℕ) ^ x6) ∧ Nat.Prime (x10 - (2 : ℕ) ^ x8)}.card := by
  refine ⟨1, one_pos, 1000001, ?_⟩
  intro x3 hx3 hx3le
  omega

end Conjectures.Cuts
