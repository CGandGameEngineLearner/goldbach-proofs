import Mathlib

theorem Conjectures.GeneralizedRamanujan.SphericalFactor : (by
  classical
  exact ∀ (I : Type) [Fintype I] (z : I → ℂ) (q : ℝ), 1 < q → (∀ i, ‖z i‖ < 1) → (∀ i, 1-z i ≠ 0 ∧ 1-z i/(q:ℂ) ≠ 0) ∧ (∏ i, (1-z i/(q:ℂ))/(1-z i)) ≠ 0) := by
  intro I _ z q hq hz
  have h (i : I) : 1-z i ≠ 0 ∧ 1-z i/(q:ℂ) ≠ 0 := by
    constructor
    · intro he
      have hx := hz i
      rw [← sub_eq_zero.mp he, norm_one] at hx
      exact lt_irrefl _ hx
    · intro he
      have h0 : (0:ℝ) < q := by linarith
      have hv := (div_eq_iff (show (q:ℂ) ≠ 0 by exact_mod_cast h0.ne')).mp (sub_eq_zero.mp he).symm
      have hx := hz i
      rw [hv, one_mul, Complex.norm_real, Real.norm_of_nonneg h0.le] at hx
      exact not_lt_of_ge hq.le hx
  exact ⟨h, Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (h i).2 (h i).1⟩
