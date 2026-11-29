import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta

namespace Conjectures.Cuts.Task41d7b479ee43cfbe04d27e7b_aux

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem log_four_le_two : Real.log 4 ≤ 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have h := log_two_le_one
  linarith

theorem log_ten_le_five : Real.log 10 ≤ 5 := by
  have h5 : Real.log 5 ≤ 4 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  have hmul : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have h2 := log_two_le_one
  linarith

theorem log_le_hundred {x : ℝ} (hx0 : 0 < x) (hx : x ≤ (10 : ℝ) ^ (20 : ℕ)) :
    Real.log x ≤ 100 := by
  have h1 : Real.log x ≤ Real.log ((10 : ℝ) ^ (20 : ℕ)) := Real.log_le_log hx0 hx
  rw [Real.log_pow] at h1
  push_cast at h1
  have h10 := log_ten_le_five
  have h20 : (20 : ℝ) * Real.log 10 ≤ 100 := by linarith
  linarith

theorem sqrt_le_ten_pow_ten {x : ℝ} (hx : x ≤ (10 : ℝ) ^ (20 : ℕ)) :
    Real.sqrt x ≤ (10 : ℝ) ^ 10 := by
  have hsq : x ≤ ((10 : ℝ) ^ 10) ^ 2 := by
    have h : ((10 : ℝ) ^ 10) ^ 2 = (10 : ℝ) ^ (20 : ℕ) := by norm_num
    rw [h]
    exact hx
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 10)]
  exact Real.sqrt_le_sqrt hsq

theorem rpow_third_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ (10 : ℝ) ^ (20 : ℕ)) :
    x ^ (1 / 3 : ℝ) ≤ 5000000 := by
  have hcube : x ≤ (5000000 : ℝ) ^ 3 := by
    have h : (5000000 : ℝ) ^ 3 = (10 : ℝ) ^ (20 : ℕ) * (5 / 4) := by norm_num
    have hx' : x ≤ (10 : ℝ) ^ (20 : ℕ) := hx
    nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ (20 : ℕ) by positivity]
  have hstep : x ^ (1 / 3 : ℝ) ≤ ((5000000 : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hx0 hcube (by norm_num)
  have heq : ((5000000 : ℝ) ^ 3) ^ (1 / 3 : ℝ) = 5000000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  linarith

theorem main {x : ℝ} (hx1 : (10 : ℝ) ^ (19 : ℕ) ≤ x) (hx2 : x ≤ (10 : ℝ) ^ (20 : ℕ)) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 1e-7 * x := by
  have h19 : (10 : ℝ) ^ (19 : ℕ) = 10000000000000000000 := by norm_num
  have hx0 : 0 < x := by linarith
  have h2 : (2 : ℝ) ≤ x := by linarith
  have hb := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound h2
  have hlog4 : Real.log 4 ≤ 2 := log_four_le_two
  have hlog4n : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hsq := sqrt_le_ten_pow_ten hx2
  have hsqn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hrp := rpow_third_le hx0.le hx2
  have hrpn : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have hlog := log_le_hundred hx0 hx2
  have hlogn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hA : Real.log 4 * Real.sqrt x ≤ 2 * (10 : ℝ) ^ 10 := by
    calc Real.log 4 * Real.sqrt x ≤ 2 * Real.sqrt x := by gcongr
      _ ≤ 2 * (10 : ℝ) ^ 10 := by gcongr
  have hB : 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ 2 * 5000000 * 100 := by
    calc 2 * x ^ (1 / 3 : ℝ) * Real.log x
        ≤ 2 * 5000000 * Real.log x := by gcongr
      _ ≤ 2 * 5000000 * 100 := by gcongr
  have hR : (1e12 : ℝ) ≤ 1e-7 * x := by
    have h : (1e-7 : ℝ) * (10 : ℝ) ^ (19 : ℕ) = 1e12 := by norm_num
    have hle : (1e-7 : ℝ) * (10 : ℝ) ^ (19 : ℕ) ≤ 1e-7 * x :=
      mul_le_mul_of_nonneg_left hx1 (by norm_num)
    linarith
  have hnum : 2 * (10 : ℝ) ^ 10 + 2 * 5000000 * 100 ≤ (1e12 : ℝ) := by norm_num
  linarith [hb.2]

end Conjectures.Cuts.Task41d7b479ee43cfbe04d27e7b_aux

theorem Conjectures.Cuts.Task41d7b479ee43cfbe04d27e7b :
    ∀ (x1 : ℝ), (10 : ℝ) ^ (19 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (20 : ℕ) →
      Chebyshev.psi x1 - Chebyshev.theta x1 ≤ 1e-7 * x1 :=
  fun _ hx1 hx2 => Conjectures.Cuts.Task41d7b479ee43cfbe04d27e7b_aux.main hx1 hx2
