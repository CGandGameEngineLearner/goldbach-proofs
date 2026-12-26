import Mathlib

/-!
# Volume 4, C3: roots of unit-norm scalars are unit-norm

Corresponds to `04-temperedness/paper.md` (section C3, line 334) of
`EDGE-Public/papers/function-field-ramanujan-and-reciprocity`
(commit 9eae387a1d9a97f76bf88f0f92381f17e39277b2):
if a scalar `y` of a normed field has `‖y‖ = 1` and `x ^ n = y` with `0 < n`,
then `‖x‖ = 1`.  The argument uses only multiplicativity of the norm (`norm_pow`)
and strict monotonicity of `t ↦ t ^ n` on `ℝ≥0`; it is kept separate from the
complex degree twist.
-/

theorem Conjectures.GeneralizedRamanujan.DeterminantRoot : (by
  classical
  exact ∀ (K : Type) [NormedField K] (x y : K) (n : ℕ), 0 < n → x^n=y → ‖y‖=1 → ‖x‖=1) := by
  intro K _ x y n hn hxy hy
  have hpow : ‖x‖ ^ n = 1 := by
    rw [← norm_pow, hxy, hy]
  have hx0 : (0 : ℝ) ≤ ‖x‖ := norm_nonneg x
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h' : ‖x‖ ^ n < 1 := by
      calc ‖x‖ ^ n < 1 ^ n := pow_lt_pow_left₀ hlt hx0 hn.ne'
        _ = 1 := one_pow n
    linarith
  · have h' : 1 < ‖x‖ ^ n := by
      calc (1 : ℝ) = 1 ^ n := (one_pow n).symm
        _ < ‖x‖ ^ n := pow_lt_pow_left₀ hgt (by norm_num) hn.ne'
    linarith
