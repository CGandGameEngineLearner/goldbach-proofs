import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Ordinary cosine coefficients of a sign sandwich.
An unweighted integral for the gap gives decay in the frequency even for
the last few coefficients. The zeroth and second coefficients of the exact
sign vanish, as needed after conversion to the Chebyshev basis. -/
set_option autoImplicit false
open Finset Real MeasureTheory
noncomputable section
namespace GoldbachGL.Angle

theorem int_cos_z (k : ℤ) :
    (∫ t in (0:ℝ)..π, cos ((k:ℝ)*t)) = if k = 0 then π else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  rw [ite_eq_right hk, intervalIntegral.integral_comp_mul_left _ hkr, integral_cos,
    mul_zero, sin_zero, sin_int_mul_pi]
  simp

theorem cos_orth (j m : ℕ) :
    (∫ t in (0:ℝ)..π, cos ((j:ℝ)*t) * cos ((m:ℝ)*t)) =
      if j=m then (if m=0 then π else π/2) else 0 := by
  let p := (j:ℤ) - (m:ℤ)
  let q := (j:ℤ) + (m:ℤ)
  have e : (fun t => cos ((j:ℝ)*t)*cos ((m:ℝ)*t)) =
      (fun t => (cos ((p:ℝ)*t) + cos ((q:ℝ)*t))/2) := by
    funext t
    rw [show (p:ℝ)*t = (j:ℝ)*t - (m:ℝ)*t by unfold p; push_cast; ring,
      show (q:ℝ)*t = (j:ℝ)*t + (m:ℝ)*t by unfold q; push_cast; ring,
      ← two_mul_cos_mul_cos]
    ring
  have hc (r : ℤ) : Continuous (fun t => cos ((r:ℝ)*t)) := by fun_prop
  rw [e, intervalIntegral.integral_div, intervalIntegral.integral_add
    ((hc p).intervalIntegrable _ _) ((hc q).intervalIntegrable _ _), int_cos_z, int_cos_z]
  by_cases h : j=m
  · rw [ite_eq_left h, ite_eq_left (show p=0 by unfold p; omega)]
    by_cases hm : m=0
    · rw [ite_eq_left hm, ite_eq_left (show q=0 by unfold q; omega)]
      ring
    · rw [ite_eq_right hm, ite_eq_right (show q≠0 by unfold q; omega), add_zero]
  · rw [ite_eq_right h, ite_eq_right (show p≠0 by unfold p; omega),
      ite_eq_right (show q≠0 by unfold q; omega), add_zero, zero_div]

theorem coeff_le_int {N m : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : ∀ t, f t = ∑ j ∈ Icc 0 N, a j * cos ((j : ℝ)*t)) (hm : m ≤ N) :
    |a m| ≤ |∫ t in (0:ℝ)..π, f t * cos ((m:ℝ)*t)| := by
  let g (j : ℕ) (t : ℝ) := a j * (cos ((j:ℝ)*t)*cos ((m:ℝ)*t))
  have he : (fun t => f t * cos ((m:ℝ)*t)) = fun t => ∑ j ∈ Icc 0 N, g j t := by
    funext t
    simp only [hf, sum_mul, g, mul_assoc]
  have hc (j : ℕ) : Continuous (g j) := by unfold g; fun_prop
  have hg (j : ℕ) : (∫ t in (0:ℝ)..π, g j t) =
      if j=m then a j * (if m=0 then π else π/2) else 0 := by
    unfold g
    rw [intervalIntegral.integral_const_mul, cos_orth, mul_ite, mul_zero]
  rw [he, intervalIntegral.integral_finsetSum (f:=g) (fun j _ => (hc j).intervalIntegrable _ _)]
  simp only [hg, sum_ite_eq', ite_eq_left (mem_Icc.mpr ⟨Nat.zero_le _,hm⟩)]
  rw [abs_mul]
  apply le_mul_of_one_le_right (abs_nonneg _)
  apply le_trans _ (le_abs_self _)
  split <;> linarith [two_le_pi]

/-- The (unnormalized) cosine moment of the exact half-interval sign. -/
def ideal (m : ℕ) := 2 * (∫ t in (0:ℝ)..π/2, cos ((m:ℝ)*t)) -
  (∫ t in (0:ℝ)..π, cos ((m:ℝ)*t))

theorem ideal_zero : ideal 0 = 0 := by
  simp [ideal]
  ring

theorem ideal_pos_index {m : ℕ} (hm : 0 < m) :
    ideal m = 2 * sin ((m:ℝ)*(π/2)) / m := by
  have hmr : (m:ℝ) ≠ 0 := by positivity
  rw [ideal, intervalIntegral.integral_comp_mul_left _ hmr,
    intervalIntegral.integral_comp_mul_left _ hmr, integral_cos, integral_cos,
    sin_nat_mul_pi, mul_zero, sin_zero, smul_eq_mul, smul_eq_mul]
  ring

theorem ideal_two : ideal 2 = 0 := by
  rw [ideal_pos_index (by decide : 0 < 2)]
  norm_num [show (2:ℝ)*(π/2)=π by ring, sin_pi]

theorem ideal_le (m : ℕ) : |ideal m| ≤ 4/((m:ℝ)+1) := by
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [ideal_zero, abs_zero]
    positivity
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [ideal_pos_index hm, abs_div, abs_mul, abs_of_pos (two_pos (α:=ℝ)),
    abs_of_pos (by positivity : (0:ℝ)<m)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (by norm_num)) (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem arc_error {a b z : ℝ} {f w : ℝ → ℝ} (hf : Continuous f) (hw : Continuous w)
    (h : a ≤ b) (hfw : ∀ t, a ≤ t → t ≤ b → |f t-z| ≤ w t) (m : ℕ) :
    |(∫ t in a..b, f t * cos ((m:ℝ)*t)) - z*(∫ t in a..b, cos ((m:ℝ)*t))| ≤
      ∫ t in a..b, w t := by
  have hc : Continuous (fun t => cos ((m:ℝ)*t)) := by fun_prop
  have hf₁ : Continuous (fun t => f t * cos ((m:ℝ)*t)) := by fun_prop
  have hz₁ : Continuous (fun t => z * cos ((m:ℝ)*t)) := by fun_prop
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (hf₁.intervalIntegrable _ _) (hz₁.intervalIntegrable _ _)]
  refine (intervalIntegral.abs_integral_le_integral_abs h).trans ?_
  refine intervalIntegral.integral_mono_on h
    (by apply Continuous.intervalIntegrable; fun_prop) (hw.intervalIntegrable _ _) ?_
  intro t ht
  rw [← sub_mul, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (hfw t ht.1 ht.2)

theorem bound_by_width {N m : ℕ} {f w : ℝ → ℝ} {a : ℕ → ℝ}
    (ha : ∀ t, f t = ∑ j ∈ Icc 0 N, a j * cos ((j:ℝ)*t)) (hm : m ≤ N)
    (hf : Continuous f) (hw : Continuous w)
    (hL : ∀ t, 0 ≤ t → t ≤ π/2 → |f t-1| ≤ w t)
    (hR : ∀ t, π/2 ≤ t → t ≤ π → |f t-(-1)| ≤ w t) :
    |a m| ≤ |ideal m| + ∫ t in (0:ℝ)..π, w t := by
  have h₁ := arc_error hf hw (by positivity : (0:ℝ) ≤ π/2) hL m
  have h₂ := arc_error hf hw (by linarith [pi_pos] : π/2 ≤ π) hR m
  have hsum (g : ℝ → ℝ) (hg : Continuous g) :
      (∫ t in (0:ℝ)..π/2, g t) + (∫ t in π/2..π, g t) = (∫ t in (0:ℝ)..π, g t) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  have hc : Continuous (fun t => cos ((m:ℝ)*t)) := by fun_prop
  refine (coeff_le_int ha hm).trans ?_
  have he : |(∫ t in (0:ℝ)..π, f t * cos ((m:ℝ)*t)) - ideal m| ≤
      ∫ t in (0:ℝ)..π, w t := by
    rw [abs_le, ideal, ← hsum (fun t => f t * cos ((m:ℝ)*t)) (by fun_prop), ← hsum _ hc, ← hsum _ hw]
    rw [abs_le] at h₁ h₂
    constructor <;> linarith
  linarith [abs_sub_abs_le_abs_sub (∫ t in (0:ℝ)..π, f t * cos ((m:ℝ)*t)) (ideal m),
    le_abs_self (|(∫ t in (0:ℝ)..π, f t * cos ((m:ℝ)*t))| - |ideal m|)]

end GoldbachGL.Angle
