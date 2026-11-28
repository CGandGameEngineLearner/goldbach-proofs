import Mathlib

noncomputable section

open Real Chebyshev

namespace SchoenfeldMiddleCut

lemma log_le_sqrt' {a : ℝ} (ha : 0 < a) : log a ≤ √a := by
  have hs := Real.sqrt_pos.2 ha
  have h := Real.log_le_sub_one_of_pos (div_pos hs (Real.exp_pos 1))
  rw [Real.log_div hs.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_sqrt ha.le] at h
  have he := Real.exp_one_gt_d9
  have htwo : 2 * √a / exp 1 ≤ √a := by
    rw [div_le_iff₀ (exp_pos _)]
    nlinarith
  rw [mul_div_assoc] at htwo
  linarith

/-- For x at least 10^6, the proper prime powers contribute at most 2.68 sqrt x. -/
lemma prime_power_gap {x : ℝ} (hx : (10 : ℝ) ^ 6 ≤ x) :
    ψ x - θ x ≤ 2.68 * √x := by
  have hx0 : 0 < x := by linarith
  let a := x ^ ((1 : ℝ) / 6)
  have ha : 0 < a := Real.rpow_pos_of_pos hx0 _
  have hx6 : a ^ 6 = x := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hs : √x = a ^ 3 := by
    rw [← hx6, show a ^ 6 = (a ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : x ^ (2 : ℝ)⁻¹ = a ^ 3 := by rwa [Real.sqrt_eq_rpow, one_div] at hs
  have h3 : x ^ (3 : ℝ)⁻¹ = a ^ 2 := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have ha10 : 10 ≤ a := by
    by_contra! ht
    have hlt := pow_lt_pow_left₀ ht ha.le (by norm_num : 6 ≠ 0)
    norm_num at hlt
    linarith
  have hl4 : log 4 ≤ 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hcomp := psi_sub_theta_le_psi_add_psi_add_psi x
  have h5 : ψ (x ^ (5 : ℝ)⁻¹) ≤ ψ (x ^ (3 : ℝ)⁻¹) :=
    psi_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  rw [h2, h3] at hcomp
  rw [h3] at h5
  have hl3 : log (a ^ 3) ≤ 3 * √a := by
    rw [Real.log_pow]
    norm_num
    linarith [log_le_sqrt' ha]
  have hsq : √(a ^ 3) * √a = a ^ 2 := by
    rw [← Real.sqrt_mul (by positivity), show a ^ 3 * a = (a ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hbig : ψ (a ^ 3) ≤ 1.4 * a ^ 3 + 6 * a ^ 2 := by
    have hone : 1 ≤ a ^ 3 := one_le_pow₀ (by linarith)
    apply (psi_le hone).trans
    calc
      _ ≤ 1.4 * a ^ 3 + 2 * √(a ^ 3) * (3 * √a) := by gcongr
      _ = _ := by linear_combination 6 * hsq
  have hsa : 2 ≤ √a := Real.le_sqrt_of_sq_le (by nlinarith)
  have htwo_sqrt : 2 * √a ≤ a := by
    have hprod := mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr hsa)
    nlinarith [Real.sq_sqrt ha.le]
  have hlog_two : log (a ^ 2) ≤ a := by
    calc
      log (a ^ 2) = 2 * log a := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * √a := by linarith [log_le_sqrt' ha]
      _ ≤ a := htwo_sqrt
  have hsmall : ψ (a ^ 2) ≤ 3.4 * a ^ 2 := by
    have hone : 1 ≤ a ^ 2 := one_le_pow₀ (by linarith)
    have h := psi_le hone
    rw [Real.sqrt_sq (by linarith)] at h
    calc
      ψ (a ^ 2) ≤ 1.4 * a ^ 2 + 2 * a * log (a ^ 2) := h.trans (by gcongr)
      _ ≤ 1.4 * a ^ 2 + 2 * a * a := by gcongr
      _ = 3.4 * a ^ 2 := by ring
  have hdom := mul_le_mul_of_nonneg_right ha10 (sq_nonneg a)
  rw [hs]
  rw [show a * a ^ 2 = a ^ 3 by ring] at hdom
  linarith only [hcomp, h5, hsmall, hbig, hdom, sq_nonneg a]

end SchoenfeldMiddleCut

-- child 1 zh: 在 30000 到 10^6 的初始区间上验证 theta 误差不超过 3.9252 sqrt x。
-- child 1 en: Certify the theta error by 3.9252 sqrt x on the initial interval from 30000 to 10^6.
-- child 2 zh: 在 10^6 到 10^10 上验证 psi 误差不超过 0.94 sqrt x。
-- child 2 en: Certify the psi error by 0.94 sqrt x on the interval from 10^6 to 10^10.
/-- The large interval is reduced to an explicit psi estimate; the initial interval
is isolated as a finite theta certificate. -/
theorem Conjectures.Cuts.Cut491cad5903e45a2838b40a9d
    (hSmall : ∀ x : ℝ, (30000 : ℝ) ≤ x → x ≤ (10 : ℝ) ^ 6 →
      |Chebyshev.theta x - x| ≤ 3.9252 * Real.sqrt x)
    (hPsi : ∀ x : ℝ, (10 : ℝ) ^ 6 ≤ x → x ≤ (10 : ℝ) ^ 10 →
      |Chebyshev.psi x - x| ≤ 0.94 * Real.sqrt x) :
    ∀ x : ℝ, (30000 : ℝ) ≤ x → x ≤ (10 : ℝ) ^ 10 →
      |Chebyshev.theta x - x| ≤ 3.9252 * Real.sqrt x := by
  intro x hxlow hxhigh
  by_cases hx : (10 : ℝ) ^ 6 ≤ x
  · have hp := hPsi x hx hxhigh
    have hg := SchoenfeldMiddleCut.prime_power_gap hx
    have hg0 : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi x)
    have he : Chebyshev.theta x - x =
        (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by ring
    rw [he]
    have htri := abs_sub (Chebyshev.psi x - x) (Chebyshev.psi x - Chebyshev.theta x)
    rw [abs_of_nonneg hg0] at htri
    calc
      |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)|
          ≤ |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := htri
      _ ≤ 0.94 * √x + 2.68 * √x := add_le_add hp hg
      _ ≤ 3.9252 * √x := by
        have hs := Real.sqrt_nonneg x
        nlinarith
  · exact hSmall x hxlow (le_of_not_ge hx)
