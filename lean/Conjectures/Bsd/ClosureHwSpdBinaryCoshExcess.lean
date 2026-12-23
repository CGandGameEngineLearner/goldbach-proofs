import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-- Hyperbolic cosine argument, following the route in openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, OAI/NumberTheory/RankCircuits/SPD/Binary.lean, Apache-2.0. -/
theorem Conjectures.Bsd.ClosureHwSpdBinaryCoshExcess : ∀ (a b c d θ φ x y : ℝ), 2 * Real.cosh x = Real.exp ((c - a - (d - b)) / 2) + Real.exp ((d - b - (c - a)) / 2) → 2 * Real.cosh y = Real.exp ((c - a - (d - b)) / 2) + Real.exp ((d - b - (c - a)) / 2) + Real.exp ((b - a + d - c) / 2) * (φ - θ) ^ 2 → 0 ≤ 2 * (y ^ 2 - x ^ 2) ∧ 2 * (y ^ 2 - x ^ 2) ≤ 2 * (Real.exp ((b - a + d - c) / 2) * (φ - θ) ^ 2) := by

  intro a b c d θ φ x y hx hy
  have hk : 0 ≤ Real.exp ((b - a + d - c) / 2) * (φ - θ) ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hxy : |x| ≤ |y| := Real.cosh_le_cosh.mp (by linarith only [hx,hy,hk])
  let u := (|y| + |x|) / 2
  let v := (|y| - |x|) / 2
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu' := Real.self_le_sinh_iff.mpr hu
  have hv' := Real.self_le_sinh_iff.mpr hv
  have hmul := mul_le_mul hu' hv' hv (hu.trans hu')
  have hsum : u + v = |y| := by dsimp [u,v]; ring
  have hdiff : u - v = |x| := by dsimp [u,v]; ring
  have hcosh : Real.cosh y - Real.cosh x = 2 * Real.sinh u * Real.sinh v := by
    rw [← Real.cosh_abs y, ← Real.cosh_abs x, ← hsum, ← hdiff, Real.cosh_add, Real.cosh_sub]
    ring
  have hsquares : 4 * u * v = y ^ 2 - x ^ 2 := by
    dsimp [u,v]
    nlinarith only [sq_abs x, sq_abs y]
  constructor
  · nlinarith only [mul_nonneg hu hv, hsquares]
  · nlinarith only [hmul, hsquares, hcosh, hx, hy]
