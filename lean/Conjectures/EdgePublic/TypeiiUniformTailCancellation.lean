import Mathlib

theorem Conjectures.EdgePublic.TypeiiUniformTailCancellation : (by
  classical
  exact (∀ (u a A B C L R : ℝ), 1 ≤ u → 0 < a → 0 ≤ C →
  |L - (1 + A / u)| ≤ C / u ^ 2 →
  |R - Real.exp (-(a * u)) * (1 + B * a)| ≤
    C * Real.exp (-(a * u)) * (a ^ 2 + a / u) →
  |L * (1 - R) / (1 - Real.exp (-(a * u))) -
    (1 + (A - B * (a * u) / (Real.exp (a * u) - 1)) / u)| ≤
    6 * (1 + C + |A| + |B|) ^ 2 / u ^ 2)) := by
  intro u a A B C L R hu ha hc hL hR
  have up : 0 < u := by linarith
  have xp : 0 < a * u := by positivity
  have ep : 0 < Real.exp (a*u) - 1 := by linarith [Real.add_one_le_exp (a*u)]
  have e0 := Real.exp_pos (a*u)
  have eq : a*u + (a*u)^2/4 ≤ Real.exp (a*u) - 1 := by
    have g := pow_le_pow_left₀ (show 0 ≤ a*u/2+1 by positivity) (Real.add_one_le_exp (a*u/2)) 2
    rw [sq (Real.exp _), ← Real.exp_add, show a*u/2+a*u/2=a*u by ring] at g
    linarith
  let X := (L-1)*u
  let Y := (R * Real.exp (a*u) - 1)*u / (Real.exp (a*u)-1)
  let Z := B*(a*u)/(Real.exp (a*u)-1)
  have hx : |X-A| * u ≤ C := by
    rw [← abs_of_pos up, ← abs_mul,
      show (X-A)*u = (L-(1+A/u))*u^2 by dsimp [X]; field_simp; ring,
      abs_mul, abs_of_pos (sq_pos_of_pos up)]
    exact (le_div_iff₀ (sq_pos_of_pos up)).mp hL
  have hy : |Y-Z| * u ≤ 4*C := by
    rw [Real.exp_neg] at hR
    have h1 := mul_le_mul_of_nonneg_right hR (show 0 ≤ Real.exp (a*u)*u^2 by positivity)
    have h2 : |Y-Z| * u * (Real.exp (a*u) - 1) =
        |R - (Real.exp (a*u))⁻¹ * (1+B*a)| * (Real.exp (a*u)*u^2) := by
      rw [mul_assoc, ← abs_of_pos (mul_pos up ep), ← abs_mul,
        ← abs_of_pos (mul_pos e0 (sq_pos_of_pos up)), ← abs_mul]
      congr 1
      dsimp [Y,Z]
      field_simp
      <;> ring
    apply (mul_le_mul_iff_left₀ ep).mp
    rw [h2]
    apply h1.trans
    rw [show C * (Real.exp (a*u))⁻¹ * (a^2+a/u)*(Real.exp (a*u)*u^2) =
      C*((a*u)^2+a*u) by field_simp]
    linarith only [mul_le_mul_of_nonneg_left eq hc, mul_nonneg hc xp.le]
  have hz : |Z| ≤ |B| := by
    dsimp [Z]
    rw [abs_div, abs_mul, abs_of_pos xp, abs_of_pos ep, div_le_iff₀ ep]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (a*u)]) (abs_nonneg B)
  have ux : |X| ≤ |A|+C := by
    linarith [le_mul_of_one_le_right (abs_nonneg (X-A)) hu, abs_sub_abs_le_abs_sub X A]
  have uy : |Y| ≤ |B|+4*C := by
    linarith [le_mul_of_one_le_right (abs_nonneg (Y-Z)) hu, abs_sub_abs_le_abs_sub Y Z]
  have ou : (1 - R) / (1 - Real.exp (-(a*u))) = 1-Y/u := by
    rw [Real.exp_neg]
    dsimp [Y]
    have ne : 1 - (Real.exp (a*u))⁻¹ ≠ 0 := by
      have : 1 < Real.exp (a*u) := by linarith
      exact ne_of_gt (sub_pos.mpr (inv_lt_one_of_one_lt₀ this))
    field_simp
    <;> ring
  rw [mul_div_assoc, ou, le_div_iff₀ (sq_pos_of_pos up)]
  change |L * (1-Y/u) - (1+(A-Z)/u)| * u^2 ≤ _
  have oo : (L * (1-Y/u) - (1+(A-Z)/u))*u^2 =
      ((X-A)*u - (Y-Z)*u) - X*Y := by
    dsimp only [X]
    field_simp
    <;> ring
  rw [← abs_of_pos (sq_pos_of_pos up), ← abs_mul, oo]
  apply (abs_sub _ _).trans
  rw [abs_mul X Y]
  have he := abs_sub ((X-A)*u) ((Y-Z)*u)
  rw [abs_mul, abs_mul, abs_of_pos up] at he
  have hxy := mul_le_mul ux uy (abs_nonneg _) (by positivity)
  nlinarith only [he, hx, hy, hxy, hc, abs_nonneg A, abs_nonneg B,
    mul_nonneg hc (abs_nonneg A), mul_nonneg hc (abs_nonneg B), mul_nonneg (abs_nonneg A) (abs_nonneg B),
    sq_nonneg C, sq_nonneg |A|, sq_nonneg |B|]