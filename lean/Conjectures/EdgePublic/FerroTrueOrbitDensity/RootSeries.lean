import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourSelect

noncomputable section
namespace FTOD
open Finset

/-- A factorization on the positive axis, listing roots with multiplicities. -/
structure RootField (t T : ℝ) (F : ℝ → ℝ) where
  n : ℕ
  z : Fin n → ℂ
  c : ℝ
  pos : 0 < c
  rate : T = t * (n:ℝ)
  unit : ∀ j, ‖z j‖ = 1
  avoid : ∀ j, z j ≠ 1
  shape : ∀ x, F x = Real.exp (T*x/2) *
    (c * ∏ j, ‖(Real.exp (-(t*x)):ℂ) - z j‖)

/-- Change of real variable that pins the third field to the origin. -/
def arcCoord (t x : ℝ) : ℝ :=
  1 - (Real.cosh (t*x) - 1) / (Real.cosh (t*3) - 1)

lemma arc_pos {t : ℝ} (ht : 0 < t) : 0 < Real.cosh (t*3) - 1 :=
  sub_pos.mpr (Real.one_lt_cosh.mpr (by positivity))

lemma arc_range {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hx' : x ≤ 3) :
    0 ≤ arcCoord t x ∧ arcCoord t x ≤ 1 := by
  unfold arcCoord
  constructor
  · refine sub_nonneg.mpr ((div_le_one (arc_pos ht)).mpr (sub_le_sub ?_ le_rfl))
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity : 0 ≤ t*x),
      abs_of_nonneg (by positivity : 0 ≤ t*3)]
    exact mul_le_mul_of_nonneg_left hx' ht.le
  · exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)) (arc_pos ht).le)

lemma arc_zero (t : ℝ) : arcCoord t 0 = 1 := by simp [arcCoord]

namespace RootField
variable {t T : ℝ} {F : ℝ → ℝ} (a : RootField t T F)

lemma norm_sq (j : Fin a.n) (r : ℝ) :
    ‖(r:ℂ) - a.z j‖^2 = r*r + 1 - 2 * (r * (a.z j).re) := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, a.unit]
  simp

lemma re_lt (j : Fin a.n) : (a.z j).re < 1 := by
  have h := a.norm_sq j 1
  rw [Complex.ofReal_one] at h
  have hp : 0 < ‖(1:ℂ) - a.z j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (a.avoid j).symm)
  nlinarith

lemma den (j : Fin a.n) (x : ℝ) : 0 < Real.cosh (t*x) - (a.z j).re :=
  sub_pos.mpr ((a.re_lt j).trans_le (Real.one_le_cosh _))

lemma factor_sq (j : Fin a.n) (x : ℝ) :
    Real.exp (t*x) * ‖(Real.exp (-(t*x)):ℂ) - a.z j‖^2 =
      2*(Real.cosh (t*x) - (a.z j).re) := by
  rw [a.norm_sq, Real.cosh_eq, Real.exp_neg]
  have he := Real.exp_pos (t*x)
  field_simp
  ring

lemma factor_ne (j : Fin a.n) (x : ℝ) :
    ‖(Real.exp (-(t*x)):ℂ) - a.z j‖ ≠ 0 := by
  intro h
  have he := a.factor_sq j x
  rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at he
  linarith [a.den j x]

lemma log_factor (j : Fin a.n) (x : ℝ) :
    t*x + 2 * Real.log ‖(Real.exp (-(t*x)):ℂ) - a.z j‖ =
      Real.log 2 + Real.log (Real.cosh (t*x) - (a.z j).re) := by
  have h := congrArg Real.log (a.factor_sq j x)
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (a.factor_ne j x)),
    Real.log_exp, Real.log_pow, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (a.den j x).ne'] at h
  rw [Nat.cast_ofNat] at h
  exact h

lemma log_shape (x : ℝ) : 2 * Real.log (F x) = 2 * Real.log a.c +
    ∑ j, (Real.log 2 + Real.log (Real.cosh (t*x) - (a.z j).re)) := by
  have hf : ∀ j ∈ (univ : Finset (Fin a.n)), ‖(Real.exp (-(t*x)):ℂ) - a.z j‖ ≠ 0 :=
    fun j _ => a.factor_ne j x
  rw [a.shape, Real.log_mul (Real.exp_pos _).ne'
    (mul_ne_zero a.pos.ne' (prod_ne_zero_iff.mpr hf)), Real.log_exp,
    Real.log_mul a.pos.ne' (prod_ne_zero_iff.mpr hf), Real.log_prod hf]
  simp only [← a.log_factor, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum]
  linear_combination x * a.rate

def fraction (j : Fin a.n) : ℝ := (Real.cosh (t*3) - 1) / (Real.cosh (t*3) - (a.z j).re)

lemma frac_pos (ht : 0 < t) (j : Fin a.n) : 0 < a.fraction j :=
  div_pos (arc_pos ht) (a.den j 3)

lemma frac_lt (j : Fin a.n) : a.fraction j < 1 := by
  rw [fraction, div_lt_one (a.den j 3)]
  linarith [a.re_lt j]

lemma log_ratio (ht : 0 < t) (j : Fin a.n) (x : ℝ) :
    Real.log (Real.cosh (t*3) - (a.z j).re) - Real.log (Real.cosh (t*x) - (a.z j).re) =
      -Real.log (1 - a.fraction j * arcCoord t x) := by
  have he : 1 - a.fraction j * arcCoord t x =
      (Real.cosh (t*x) - (a.z j).re) / (Real.cosh (t*3) - (a.z j).re) := by
    have hd := a.den j 3
    have h0 := arc_pos ht
    unfold fraction arcCoord
    field_simp
    ring
  rw [he, Real.log_div (a.den j x).ne' (a.den j 3).ne', neg_sub]

theorem diff (ht : 0 < t) (x : ℝ) :
    fieldRate T F 3 - fieldRate T F x =
      (2*T)⁻¹ * ∑ j, -Real.log (1 - a.fraction j * arcCoord t x) := by
  have he : 2 * Real.log (F 3) - 2 * Real.log (F x) =
      ∑ j, -Real.log (1 - a.fraction j * arcCoord t x) := by
    rw [a.log_shape, a.log_shape, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [add_sub_add_left_eq_sub, a.log_ratio ht]
  rw [← he]
  unfold fieldRate
  rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

end RootField
end FTOD

end

noncomputable section
namespace FTOD
open Finset

/-- Positive power series in the field coordinate. The zero field is included
for each row, with no uniform convergence requirement there. -/
structure ArcExpansion (t : ℝ) (g : ℝ → ℝ) where
  d : ℕ → ℝ
  nn : ∀ k, 0 ≤ d k
  expand : ∀ x, 0 ≤ x → x ≤ 3 →
    HasSum (fun k => d k * arcCoord t x ^ (k+1)) (g 3 - g x)

namespace RootField
variable {t T : ℝ} {F : ℝ → ℝ} (a : RootField t T F)

def coef (k : ℕ) : ℝ :=
  (2*T)⁻¹ * ∑ j, a.fraction j ^ (k+1) / (k+1:ℝ)

lemma coef_nn (ht : 0 < t) (hT : 0 < T) (k : ℕ) : 0 ≤ a.coef k := by
  apply mul_nonneg (by positivity)
  exact sum_nonneg fun j _ => div_nonneg (pow_nonneg (a.frac_pos ht j).le _) (by positivity)

lemma single_expand (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3) (j : Fin a.n) :
    HasSum (fun k : ℕ => (a.fraction j * arcCoord t x)^(k+1) / (k+1:ℝ))
      (-Real.log (1 - a.fraction j * arcCoord t x)) := by
  obtain ⟨hy, hy'⟩ := arc_range ht hx hx'
  have hp := a.frac_pos ht j
  apply Real.hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_nonneg (mul_nonneg hp.le hy)]
  exact (mul_le_of_le_one_right hp.le hy').trans_lt (a.frac_lt j)

lemma coef_sum (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3) :
    HasSum (fun k => a.coef k * arcCoord t x ^ (k+1))
      (fieldRate T F 3 - fieldRate T F x) := by
  have he := hasSum_sum (s := univ) (fun j _ => a.single_expand ht hx hx' j)
  rw [a.diff ht]
  convert he.mul_left ((2*T)⁻¹) using 1
  funext k
  rw [coef, mul_assoc, sum_mul]
  refine congrArg ((2*T)⁻¹ * ·) (sum_congr rfl fun j _ => ?_)
  rw [mul_pow, div_mul_eq_mul_div]

def series (ht : 0 < t) (hT : 0 < T) : ArcExpansion t (fieldRate T F) where
  d := a.coef
  nn := a.coef_nn ht hT
  expand := fun _ => a.coef_sum ht

end RootField

namespace ArcExpansion
variable {t : ℝ} {g : ℝ → ℝ} (a : ArcExpansion t g)

lemma at_zero : HasSum a.d (g 3 - g 0) := by
  simpa only [arc_zero, one_pow, mul_one] using a.expand 0 le_rfl (by norm_num)

lemma bound (k : ℕ) : a.d k ≤ g 3 - g 0 := by
  rw [← a.at_zero.tsum_eq]
  exact a.at_zero.summable.le_tsum k fun j _ => a.nn j

include a in
lemma zero_le_field (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3) :
    g 0 ≤ g x := by
  have hr := arc_range ht hx hx'
  have hle : g 3 - g x ≤ g 3 - g 0 := by
    rw [← (a.expand x hx hx').tsum_eq, ← a.at_zero.tsum_eq]
    exact (a.expand x hx hx').summable.tsum_le_tsum (fun k =>
      mul_le_of_le_one_right (a.nn k) (pow_le_one₀ hr.1 hr.2)) a.at_zero.summable
  linarith

end ArcExpansion
end FTOD

end
