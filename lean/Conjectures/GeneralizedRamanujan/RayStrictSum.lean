import Mathlib

/-!
# Generalized Ramanujan — ray strict summability (Volume 4, S3)

Manuscript: `papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L210`
(fixed commit `9eae387a1d9a97f76bf88f0f92381f17e39277b2`), the generic pointwise temperedness
step C3: for a complex weight `z` with `‖z‖ < 1` and any monomial `n^k`, the squared norms of
`n^k * z^n` form a summable family.  The proof rewrites the summand as a polynomial weight times
a geometric factor of ratio `‖z‖^2 < 1`, and then invokes Mathlib's
`summable_pow_mul_geometric_of_norm_lt_one` (polynomially weighted geometric summability).
-/

theorem Conjectures.GeneralizedRamanujan.RayStrictSum : (by
  classical
  exact ∀ (z : ℂ) (k : ℕ), ‖z‖ < 1 → Summable (fun n : ℕ => ‖(n:ℂ)^k*z^n‖^2)) := by
  classical
  intro z k hz
  -- The geometric ratio `‖z‖^2` is strictly below `1`.
  have hz2 : ‖(‖z‖ ^ 2 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg z, hz]
  -- Rewrite the summand: `‖(n:ℂ)^k * z^n‖^2 = (n:ℝ)^(2k) * (‖z‖^2)^n`.
  have hterm : (fun n : ℕ => ‖(n:ℂ)^k * z^n‖^2)
      = fun n : ℕ => (n : ℝ) ^ (2 * k) * ((‖z‖ ^ 2) ^ n) := by
    funext n
    rw [norm_mul, mul_pow, norm_pow, norm_pow, Complex.norm_natCast, ← pow_mul, ← pow_mul,
      mul_comm k 2, mul_comm n 2, pow_mul (a := ‖z‖), pow_mul]
  rw [hterm]
  exact summable_pow_mul_geometric_of_norm_lt_one (2 * k) hz2
