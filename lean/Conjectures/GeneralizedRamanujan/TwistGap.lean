import Mathlib

/-- EDGE-Public IV B5 (`04-temperedness/paper.md`, L252): for distinct real exponent
vectors `x, y` whose difference is orthogonal to `y`, the pairing `⟨x, y⟩` equals
`‖x‖^2 - ‖x-y‖^2`, hence is strictly smaller than `‖x‖^2`.
The Levi-induction step that excludes the equality case is a separate input. -/
theorem Conjectures.GeneralizedRamanujan.TwistGap : (by
  classical
  exact ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E), inner ℝ (x-y) y = 0 → x ≠ y → inner ℝ x y = ‖x‖^2 - ‖x-y‖^2 ∧ inner ℝ x y < ‖x‖^2) := by
  intro E _ _ x y horth hne
  -- normality: inner product of `x` with `y` is the squared norm of `y`
  have hself : inner ℝ y y = ‖y‖ ^ 2 := real_inner_self_eq_norm_sq y
  have hsub : inner ℝ (x - y) y = inner ℝ x y - inner ℝ y y := inner_sub_left x y y
  have hxy : inner ℝ x y = ‖y‖ ^ 2 := by
    rw [hsub, hself] at horth
    linarith
  -- expansion of the difference vector
  have hdist : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hpos : (0:ℝ) < ‖x - y‖ ^ 2 := by
    have : ‖x - y‖ ≠ 0 := by
      intro h0
      exact hne (sub_eq_zero.mp (norm_eq_zero.mp h0))
    positivity
  constructor
  · rw [hdist, hxy]; ring
  · rw [hdist, hxy] at hpos
    linarith
