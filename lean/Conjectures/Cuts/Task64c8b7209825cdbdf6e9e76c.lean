import Mathlib

namespace Conjectures.Cuts.Task64c8b7209825cdbdf6e9e76c_aux

private lemma vacuous (x1 : ℝ) (h1 : x1 ≤ (99999999999999 : ℝ))
    (h2 : (10 : ℝ) ^ (14 : ℕ) ≤ x1) : False := by
  have h : (10 : ℝ) ^ (14 : ℕ) = (100000000000000 : ℝ) := by norm_num
  linarith

end Conjectures.Cuts.Task64c8b7209825cdbdf6e9e76c_aux

theorem Conjectures.Cuts.Task64c8b7209825cdbdf6e9e76c :
    ∀ x1 ≤ (99999999999999 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (19 : ℕ) →
      x1 - Chebyshev.psi x1 ≤ 0.94 * √x1 := by
  intro x1 h1 h2 h3
  exact False.elim (Conjectures.Cuts.Task64c8b7209825cdbdf6e9e76c_aux.vacuous x1 h1 h2)
