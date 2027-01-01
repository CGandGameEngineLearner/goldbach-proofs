import Mathlib

theorem Conjectures.EdgePublic.TypeiiCompressedLatticeSoftSymbol : (by
  classical
  exact (∀ x y : ℝ, |x| ≤ Real.pi → |y| ≤ Real.pi →
  let p := 4 * Real.sin (x / 2) ^ 2
  let u := 4 * Real.sin ((y + x / 2) / 2) ^ 2
  let v := 4 * Real.sin ((y - x / 2) / 2) ^ 2
  let Z := u + v - p / 2
  (x^4 + y^2) / 256 ≤ Z ∧ Z ≤ 2 * (x^4 + y^2) ∧ (u - v)^2 ≤ 2 * p * Z)) := by
  intro x y hx hy p u v Z
  have hπ := Real.pi_pos
  have hπ2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
  have hcos (t : ℝ) (ht : |t| ≤ Real.pi) :
      t^2 / 5 ≤ 1 - Real.cos t := by
    have h : 1 / 5 ≤ 2 / Real.pi^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    linarith [Real.cos_le_one_sub_mul_cos_sq ht, mul_le_mul_of_nonneg_right h (sq_nonneg t)]
  have ha : 0 ≤ Real.cos (x / 2) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  have hax := hcos (x/2) (by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith)
  have hby := hcos y hy
  have hx1 : x^2 / 20 ≤ 1 - Real.cos (x/2) := by linarith
  have hx2 : 1 - Real.cos (x/2) ≤ x^2 / 8 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := x/2)]
  have hy2 : 1 - Real.cos y ≤ y^2 / 2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
  have half (t : ℝ) : 4 * Real.sin (t / 2)^2 = 2 * (1 - Real.cos t) := by
    have h := Real.cos_two_mul_eq_one_sub (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    linarith
  have huv : u - v = 4 * Real.sin y * Real.sin (x/2) := by
    dsimp [u,v]
    rw [half, half, Real.cos_add, Real.cos_sub]
    ring
  have hz : Z = 2 * (1 - Real.cos (x/2))^2 + 4 * Real.cos (x/2) * (1 - Real.cos y) := by
    dsimp [Z,u,v,p]
    rw [half, half, Real.cos_add, Real.cos_sub]
    linarith [Real.sin_sq_add_cos_sq (x/2)]
  have hz' : Z = 2 * Real.sin y ^ 2 + 2 * (Real.cos y - Real.cos (x/2))^2 := by
    rw [hz]
    linarith [Real.sin_sq_add_cos_sq y]
  have hZx : x^4 ≤ 200 * Z := by
    rw [hz]
    linarith [pow_le_pow_left₀ (by positivity) hx1 2,
      mul_nonneg ha (sub_nonneg.mpr (Real.cos_le_one y))]
  have hZy : 1 - Real.cos y ≤ Z := by
    rcases le_total (Real.cos y) 0 with h|h
    · rw [hz]
      linarith [mul_nonpos_of_nonneg_of_nonpos ha h, sq_nonneg (Real.cos (x/2)),
        Real.neg_one_le_cos y]
    · rw [hz']
      linarith [Real.sin_sq_add_cos_sq y, mul_nonneg h (sub_nonneg.mpr (Real.cos_le_one y)),
        sq_nonneg (Real.cos y - Real.cos (x/2)), sq_nonneg (Real.sin y)]
  refine ⟨by linarith [sq_nonneg y, sq_nonneg (x^2)], ?_, ?_⟩
  · rw [hz]
    linarith [pow_le_pow_left₀ (sub_nonneg.mpr (Real.cos_le_one _)) hx2 2,
      mul_le_mul_of_nonneg_right (Real.cos_le_one (x/2)) (sub_nonneg.mpr (Real.cos_le_one y)),
      sq_nonneg (x^2)]
  · rw [huv, hz']
    dsimp [p]
    linarith [mul_nonneg (sq_nonneg (Real.sin (x/2))) (sq_nonneg (Real.cos y - Real.cos (x/2)))]
