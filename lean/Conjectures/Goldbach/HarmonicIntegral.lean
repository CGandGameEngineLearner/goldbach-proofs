import Mathlib

theorem Conjectures.Goldbach.HarmonicIntegral :
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
    ∀ m : ℤ, intervalIntegral (fun t => E ((m:ℝ)*t)) (0:ℝ) 1 MeasureTheory.volume = if m=0 then 1 else 0 := by
  dsimp only
  intro m
  by_cases hm : m = 0
  · subst hm
    simp
  · have hmc : ((m:ℂ)) ≠ 0 := by exact_mod_cast hm
    have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hc : (2 * (Real.pi:ℂ) * Complex.I * (m:ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) hmc
    have hfun : (fun t : ℝ => Complex.exp (((2*Real.pi*((m:ℝ)*t):ℝ):ℂ)*Complex.I))
        = fun t : ℝ => Complex.exp ((2 * (Real.pi:ℂ) * Complex.I * (m:ℂ)) * t) := by
      funext t
      congr 1
      push_cast
      ring
    rw [hfun, integral_exp_mul_complex hc, if_neg hm]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero]
    have hexp : Complex.exp (2 * (Real.pi:ℂ) * Complex.I * (m:ℂ)) = 1 := by
      rw [show 2 * (Real.pi:ℂ) * Complex.I * (m:ℂ) = (m:ℤ) * (2 * (Real.pi:ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [hexp, Complex.exp_zero]
    simp
