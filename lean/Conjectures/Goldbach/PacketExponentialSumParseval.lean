import Mathlib

open Finset intervalIntegral Complex

theorem Conjectures.Goldbach.PacketExponentialSumParseval : (∀ (n : ℕ) (w : ℕ → ℝ),
  (∫ t in (0:ℝ)..1, ‖∑ k ∈ Finset.range (n+1),
      (w k : ℂ) * Complex.exp (((2*Real.pi*(k:ℝ)*t : ℝ) : ℂ) * Complex.I)‖ ^ 2)
    = ∑ k ∈ Finset.range (n+1), (w k) ^ 2) := by
  intro n w
  have horth : ∀ k l : ℕ,
      (∫ t in (0:ℝ)..1,
        Complex.exp (((2*Real.pi*(k:ℝ)*t : ℝ) : ℂ) * Complex.I) *
          star (Complex.exp (((2*Real.pi*(l:ℝ)*t : ℝ) : ℂ) * Complex.I)))
        = if k = l then 1 else 0 := by
    intro k l
    have hexp : ∀ t : ℝ,
        Complex.exp (((2*Real.pi*(k:ℝ)*t : ℝ) : ℂ) * Complex.I) *
            star (Complex.exp (((2*Real.pi*(l:ℝ)*t : ℝ) : ℂ) * Complex.I))
          = Complex.exp ((2*Real.pi*Complex.I*((k:ℂ)-(l:ℂ))) * (t:ℂ)) := by
      intro t
      have hstar : star (Complex.exp (((2*Real.pi*(l:ℝ)*t : ℝ) : ℂ) *
            Complex.I))
          = Complex.exp (-(((2*Real.pi*(l:ℝ)*t : ℝ) : ℂ) * Complex.I)) := by
        rw [Complex.exp_ofReal_mul_I]
        have hneg : -(((2*Real.pi*(l:ℝ)*t : ℝ) : ℂ) * Complex.I)
            = ((-(2*Real.pi*(l:ℝ)*t) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hneg, Complex.exp_ofReal_mul_I]
        simp [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
      rw [hstar, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    by_cases h : k = l
    · subst h
      rw [if_pos rfl, intervalIntegral.integral_congr (fun t _ => hexp t)]
      simp
    · rw [if_neg h]
      have hc : (2*Real.pi*Complex.I*((k:ℂ)-(l:ℂ))) ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero
          · exact_mod_cast mul_ne_zero (by norm_num) Real.pi_ne_zero
          · exact Complex.I_ne_zero
        · simp [sub_ne_zero, h]
      rw [intervalIntegral.integral_congr (fun t _ => hexp t),
        integral_exp_mul_complex hc]
      have hexp1 : Complex.exp (2*Real.pi*Complex.I*((k:ℂ)-(l:ℂ))) = 1 := by
        have h := Complex.exp_int_mul_two_pi_mul_I ((k:ℤ)-(l:ℤ))
        convert h using 2
        push_cast
        ring
      simp [hexp1]
  have hexpand : ∀ t : ℝ,
      ‖∑ k ∈ Finset.range (n+1),
          (w k : ℂ) * Complex.exp (((2*Real.pi*(k:ℝ)*t : ℝ) : ℂ) *
            Complex.I)‖ ^ 2
        = (∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),
            ((w k * w l : ℝ) : ℂ) *
              (Complex.exp (((2*Real.pi*(k:ℝ)*t : ℝ) : ℂ) * Complex.I) *
                star (Complex.exp (((2*Real.pi*(l:ℝ)*t : ℝ) : ℂ) *
                  Complex.I)))).re := by
    intro t
    set z := ∑ k ∈ Finset.range (n+1),
      (w k : ℂ) * Complex.exp (((2*Real.pi*(k:ℝ)*t : ℝ) : ℂ) * Complex.I)
    have hnorm : ‖z‖ ^ 2 = (z * star z).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [Complex.mul_re, Complex.star_def]
    rw [hnorm]
    congr 1
    rw [star_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp [star_mul]
    ring
  rw [intervalIntegral.integral_congr (fun t _ => hexpand t)]
  have hint : IntervalIntegrable
      (fun t => ∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),
        ((w k * w l : ℝ) : ℂ) *
          (Complex.exp (((2*Real.pi*(k:ℝ)*t : ℝ) : ℂ) * Complex.I) *
            star (Complex.exp (((2*Real.pi*(l:ℝ)*t : ℝ) : ℂ) *
              Complex.I)))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hre : (∫ t in (0:ℝ)..1,
        (∑ k ∈ Finset.range (n+1), ∑ l ∈ Finset.range (n+1),
          ((w k * w l : ℝ) : ℂ) *
            (Complex.exp (((2*Real.pi*(k:ℝ)*t : ℝ) : ℂ) * Complex.I) *
              star (Complex.exp (((2*Real.pi*(l:ℝ)*t : ℝ) : ℂ) *
                Complex.I)))).re)
      = (∫ t in (0:ℝ)..1, ∑ k ∈ Finset.range (n+1),
          ∑ l ∈ Finset.range (n+1),
          ((w k * w l : ℝ) : ℂ) *
            (Complex.exp (((2*Real.pi*(k:ℝ)*t : ℝ) : ℂ) * Complex.I) *
              star (Complex.exp (((2*Real.pi*(l:ℝ)*t : ℝ) : ℂ) *
                Complex.I)))).re := by
    have h := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hint
    simp only [Complex.reCLM_apply, Function.comp_apply] at h
    exact h
  rw [hre]
  rw [intervalIntegral.integral_finsetSum]
  · have hdiag : (∑ k ∈ Finset.range (n+1),
        ∫ t in (0:ℝ)..1, ∑ l ∈ Finset.range (n+1),
          ((w k * w l : ℝ) : ℂ) *
            (Complex.exp (((2*Real.pi*(k:ℝ)*t : ℝ) : ℂ) * Complex.I) *
              star (Complex.exp (((2*Real.pi*(l:ℝ)*t : ℝ) : ℂ) *
                Complex.I))))
        = ((∑ k ∈ Finset.range (n+1), (w k) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.sum_eq_single k]
        · rw [intervalIntegral.integral_const_mul, horth k k]
          simp
          push_cast
          ring
        · intro l _ hlk
          rw [intervalIntegral.integral_const_mul, horth k l]
          simp [Ne.symm hlk]
        · intro hk'
          exact absurd hk hk'
      · intro l _
        apply Continuous.intervalIntegrable
        fun_prop
    rw [hdiag]
    simp [← Complex.ofReal_pow]
  · intro k _
    apply Continuous.intervalIntegrable
    fun_prop
