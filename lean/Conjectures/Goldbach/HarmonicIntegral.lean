import Mathlib

/-! Restores the registered `L-goldbach-harmonic-integral` lemma: the first Fourier
coefficient of the exponential `x ↦ exp (2 π i x)` over the unit interval vanishes for every
non-zero integer frequency and equals one at frequency zero. -/

namespace GoldbachResearch.HarmonicIntegral

private lemma hasDerivAt_exp_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ => (c * (s : ℂ))) c t := by
    simpa using (hasDerivAt_id (x := t)).ofReal_comp.const_mul c
  simpa [mul_comm] using h1.cexp

private lemma integral_exp_mul (c : ℂ) (hc : c ≠ 0) :
    intervalIntegral (fun t : ℝ => Complex.exp (c * (t : ℂ))) (0 : ℝ) 1 MeasureTheory.volume
      = (Complex.exp c - 1) / c := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h := (hasDerivAt_exp_mul c t).div_const c
    simpa [mul_comm, mul_left_comm, mul_assoc, hc] using h
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (c * (t : ℂ))) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (c * (t : ℂ))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = Complex.exp c := by norm_num
  have h0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [h1, h0]
  field_simp

end GoldbachResearch.HarmonicIntegral

theorem Conjectures.Goldbach.HarmonicIntegral :
    (let E := fun x : ℝ => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I);
     ∀ m : ℤ, intervalIntegral (fun t => E ((m : ℝ) * t)) (0 : ℝ) 1 MeasureTheory.volume =
       if m = 0 then 1 else 0) := by
  dsimp only
  intro m
  by_cases hm : m = 0
  · subst hm
    norm_num
  · have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hreal : (2 * Real.pi * (m : ℝ) : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hmR
    have hc : (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact_mod_cast hreal
    have hpoint : ∀ t : ℝ,
        Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I)
          = Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I * (t : ℂ)) := by
      intro t
      congr 1
      push_cast
      ring
    have hmain : intervalIntegral
        (fun t : ℝ => Complex.exp (((2 * Real.pi * ((m : ℝ) * t) : ℝ) : ℂ) * Complex.I))
        (0 : ℝ) 1 MeasureTheory.volume = 0 := by
      simp only [hpoint]
      rw [GoldbachResearch.HarmonicIntegral.integral_exp_mul _ hc]
      have hexp : Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
        have h2pi : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I
            = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [h2pi]
        exact Complex.exp_int_mul_two_pi_mul_I m
      rw [hexp]
      norm_num
    rw [hmain]
    simp [hm]
