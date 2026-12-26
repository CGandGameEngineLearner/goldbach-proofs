import Mathlib

theorem Conjectures.GeneralizedRamanujan.RayNormalize : (by
  classical
  exact ∀ (w : ℕ → ℝ) (f : ℕ → ℂ) (a r : ℝ), 0 < a → 0 < r → (∀ n, a*r^n ≤ w n) → Summable (fun n => w n*‖f n‖^2) → Summable (fun n => ‖((Real.sqrt r : ℂ)^n)*f n‖^2)) := by
  classical
  intro w f a r ha hr hw hsum
  have hterm : ∀ n : ℕ,
      ‖((Real.sqrt r : ℂ) ^ n) * f n‖ ^ 2 = r ^ n * ‖f n‖ ^ 2 := by
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg r), mul_pow]
    congr 1
    rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hr.le]
  have hmaj : Summable (fun n : ℕ => a⁻¹ * (w n * ‖f n‖ ^ 2)) :=
    hsum.mul_left a⁻¹
  refine hmaj.of_nonneg_of_le (fun n => sq_nonneg _) ?_
  intro n
  rw [hterm n]
  have hx : 0 ≤ ‖f n‖ ^ 2 := sq_nonneg _
  have h1 : a * r ^ n * ‖f n‖ ^ 2 ≤ w n * ‖f n‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (hw n) hx
  have h2 : a⁻¹ * (a * r ^ n * ‖f n‖ ^ 2) ≤ a⁻¹ * (w n * ‖f n‖ ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
  have heq : a⁻¹ * (a * r ^ n * ‖f n‖ ^ 2) = r ^ n * ‖f n‖ ^ 2 := by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt ha), one_mul]
  rwa [heq] at h2
