import New.Colmez.PseudoThetaKeyLemma

/-!
# The Iwasawa invariants `δ_v`, `ρ_v` of `GL₂(ℝ)`: equivariance

Source: X. Yuan, S. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018), §6.2.
The invariants `δ_v`, `ρ_v` of `GL₂(ℝ)` at a real place are defined there through the Iwasawa
decomposition `g = (a b; 0 d) · k_θ`, `a > 0`. `ERH.Colmez.realDelta`, `ERH.Colmez.realRho`
(`PseudoThetaKeyLemma.lean`) are closed formulas for them. This file proves the transformation
rules that the identity (6.2.1) and the proof of Lemma 6.1 use:

* `realDelta_upperTriangular_mul`: `δ_v((a b; 0 d) g) = |a / d| ^ (1/2) δ_v(g)`;
* `realDelta_mul_rotation'`: `δ_v(g k_θ) = δ_v(g)`;
* `realRho_mul_rotation'`: `ρ_v(g k_θ) = ρ_v(g) e ^ (i θ)`;
* `realRho_upperTriangular_mul`: `ρ_v((a b; 0 d) g) = ρ_v(g)` for `a > 0`, `d ≠ 0`, `det g ≠ 0`.
-/

noncomputable section

namespace ERH.Colmez

open Complex

lemma upperTriangular_mul_one_zero (a b d : ℝ) (g : Matrix (Fin 2) (Fin 2) ℝ) :
    (upperTriangular a b d * g) 1 0 = d * g 1 0 := by
  simp [upperTriangular, Matrix.mul_apply, Fin.sum_univ_two]

lemma upperTriangular_mul_one_one (a b d : ℝ) (g : Matrix (Fin 2) (Fin 2) ℝ) :
    (upperTriangular a b d * g) 1 1 = d * g 1 1 := by
  simp [upperTriangular, Matrix.mul_apply, Fin.sum_univ_two]

lemma det_upperTriangular (a b d : ℝ) : (upperTriangular a b d).det = a * d := by
  rw [Matrix.det_fin_two]
  simp [upperTriangular]

lemma det_rotation (θ : ℝ) : (rotation θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotation, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  linear_combination Real.cos_sq_add_sin_sq θ

lemma mul_rotation_one_zero (g : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    (g * rotation θ) 1 0 = g 1 0 * Real.cos θ - g 1 1 * Real.sin θ := by
  simp [rotation, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma mul_rotation_one_one (g : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    (g * rotation θ) 1 1 = g 1 0 * Real.sin θ + g 1 1 * Real.cos θ := by
  simp [rotation, Matrix.mul_apply, Fin.sum_univ_two]

lemma bottomRow_sq_mul_rotation (g : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    (g * rotation θ) 1 0 ^ 2 + (g * rotation θ) 1 1 ^ 2 = g 1 0 ^ 2 + g 1 1 ^ 2 := by
  rw [mul_rotation_one_zero, mul_rotation_one_one]
  linear_combination (g 1 0 ^ 2 + g 1 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- `δ_v((a b; 0 d) g) = |a / d| ^ (1/2) δ_v(g)`. -/
theorem realDelta_upperTriangular_mul (a b d : ℝ) (hd : d ≠ 0) (g : Matrix (Fin 2) (Fin 2) ℝ) :
    realDelta (upperTriangular a b d * g) = √(|a| / |d|) * realDelta g := by
  have hd' : 0 < |d| := abs_pos.2 hd
  have hrow : (d * g 1 0) ^ 2 + (d * g 1 1) ^ 2 = d ^ 2 * (g 1 0 ^ 2 + g 1 1 ^ 2) := by ring
  rw [realDelta, realDelta, upperTriangular_mul_one_zero, upperTriangular_mul_one_one,
    Matrix.det_mul, det_upperTriangular, hrow, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq_eq_abs,
    abs_mul, abs_mul, Real.sqrt_mul (mul_nonneg (abs_nonneg a) hd'.le),
    Real.sqrt_mul (abs_nonneg a), Real.sqrt_div (abs_nonneg a)]
  have h : √|d| * √|d| = |d| := Real.mul_self_sqrt hd'.le
  have hs : √|d| ≠ 0 := (Real.sqrt_pos.2 hd').ne'
  have hk : √|a| * √|d| / |d| = √|a| / √|d| := by
    rw [div_eq_div_iff hd'.ne' hs]
    linear_combination √|a| * h
  rw [mul_div_mul_comm, hk]

/-- `δ_v(g k_θ) = δ_v(g)`. -/
theorem realDelta_mul_rotation' (g : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    realDelta (g * rotation θ) = realDelta g := by
  rw [realDelta, realDelta, bottomRow_sq_mul_rotation, Matrix.det_mul, det_rotation, mul_one]

/-- `ρ_v(g k_θ) = ρ_v(g) e ^ (i θ)`. -/
theorem realRho_mul_rotation' (g : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    realRho (g * rotation θ) = realRho g * exp (θ * I) := by
  rw [realRho, realRho, bottomRow_sq_mul_rotation, Matrix.det_mul, det_rotation, mul_one,
    mul_rotation_one_zero, mul_rotation_one_one, exp_mul_I]
  have hI : I ^ 2 = -1 := I_sq
  push_cast
  rw [div_mul_eq_mul_div]
  congr 1
  linear_combination ((if 0 < g.det then (1 : ℂ) else -1) * (g 1 0 : ℂ) *
    Complex.sin (θ : ℂ)) * hI

/-- `ρ_v((a b; 0 d) g) = ρ_v(g)` for `a > 0`, `d ≠ 0` and `det g ≠ 0`. -/
theorem realRho_upperTriangular_mul (a b d : ℝ) (ha : 0 < a) (hd : d ≠ 0)
    (g : Matrix (Fin 2) (Fin 2) ℝ) (hg : g.det ≠ 0) :
    realRho (upperTriangular a b d * g) = realRho g := by
  have hrow : (d * g 1 0) ^ 2 + (d * g 1 1) ^ 2 = d ^ 2 * (g 1 0 ^ 2 + g 1 1 ^ 2) := by ring
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hnum : ((d * g 1 1 : ℝ) : ℂ) - ((d * g 1 0 : ℝ) : ℂ) * I =
      (d : ℂ) * ((g 1 1 : ℂ) - (g 1 0 : ℂ) * I) := by
    push_cast; ring
  have key (S X r : ℂ) : S * ((d : ℂ) * X) / ((d : ℂ) * r) = S * X / r := by
    rw [mul_left_comm, mul_div_mul_left _ _ hdC]
  have key' (S X r : ℂ) : S * ((d : ℂ) * X) / (-(d : ℂ) * r) = -S * X / r := by
    rw [neg_mul, div_neg, key, neg_mul, neg_div]
  rw [realRho, realRho, upperTriangular_mul_one_zero, upperTriangular_mul_one_one,
    Matrix.det_mul, det_upperTriangular, hrow, Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq_eq_abs,
    hnum]
  rcases lt_or_gt_of_ne hd with h | h
  · have had : a * d < 0 := mul_neg_of_pos_of_neg ha h
    rw [abs_of_neg h, ofReal_mul, ofReal_neg]
    rcases lt_or_gt_of_ne hg with hg' | hg'
    · simp only [mul_pos_of_neg_of_neg had hg', not_lt.2 hg'.le, ↓reduceIte]
      rw [key']
    · simp only [not_lt.2 (mul_neg_of_neg_of_pos had hg').le, hg', ↓reduceIte]
      rw [key', neg_neg]
  · have had : 0 < a * d := mul_pos ha h
    rw [abs_of_pos h, ofReal_mul]
    rcases lt_or_gt_of_ne hg with hg' | hg'
    · simp only [not_lt.2 (mul_neg_of_pos_of_neg had hg').le, not_lt.2 hg'.le, ↓reduceIte]
      rw [key]
    · simp only [mul_pos had hg', hg', ↓reduceIte]
      rw [key]

end ERH.Colmez
