import Mathlib

theorem Conjectures.Goldbach.LiLiuRelativeSampleGramDiagonalSeparation : (∀ N j k : ℕ,
  Real.exp 10 < (N : ℝ) → j < k →
  ((1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1)) ≠
    ((1 / 9 : ℂ) + Complex.I / ((k : ℂ) + 1)) ∧
  ‖((1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1)) -
      ((1 / 9 : ℂ) + Complex.I / ((k : ℂ) + 1))‖ =
    1 / ((j : ℝ) + 1) - 1 / ((k : ℝ) + 1) ∧
  0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) < 1 / ((j : ℝ) + 1) ∧
  (((1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1)) +
      star ((1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1))) = (2 / 9 : ℂ) ∧
  0 < Real.pi * (2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
        (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ))) ∧
  Real.pi * (2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
        (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ))) < Real.pi ∧
  0 < Real.sin (Real.pi * (2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
        (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ)))) ∧
  Real.sin (Real.pi * (2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
        (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ)))) ≠ 0) := by
  intro N j k hN hjk
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hjk1 : (j : ℝ) + 1 < (k : ℝ) + 1 := by
    have h : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
    linarith
  have hb : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hba : 1 / ((k : ℝ) + 1) < 1 / ((j : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hj1 hjk1
  have hzj : ((1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1)) =
      (1 / 9 : ℂ) + (1 / ((j : ℝ) + 1) : ℝ) * Complex.I := by
    push_cast
    field_simp
  have hzk : ((1 / 9 : ℂ) + Complex.I / ((k : ℂ) + 1)) =
      (1 / 9 : ℂ) + (1 / ((k : ℝ) + 1) : ℝ) * Complex.I := by
    push_cast
    field_simp
  have hne : ((1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1)) ≠
      ((1 / 9 : ℂ) + Complex.I / ((k : ℂ) + 1)) := by
    rw [hzj, hzk]
    intro h
    have h3 := add_left_cancel h
    have h4 := mul_right_cancel₀ Complex.I_ne_zero h3
    have h5 : 1 / ((j : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by exact_mod_cast h4
    linarith
  have hnorm : ‖((1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1)) -
        ((1 / 9 : ℂ) + Complex.I / ((k : ℂ) + 1))‖ =
      1 / ((j : ℝ) + 1) - 1 / ((k : ℝ) + 1) := by
    rw [hzj, hzk]
    have hdiff : ((1 / 9 : ℂ) + (1 / ((j : ℝ) + 1) : ℝ) * Complex.I) -
        ((1 / 9 : ℂ) + (1 / ((k : ℝ) + 1) : ℝ) * Complex.I) =
        ((1 / ((j : ℝ) + 1) - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hdiff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hba)]
  have hstar : (((1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1)) +
        star ((1 / 9 : ℂ) + Complex.I / ((j : ℂ) + 1))) = (2 / 9 : ℂ) := by
    rw [hzj]
    apply Complex.ext <;> simp <;> norm_num
  have hlog : (10 : ℝ) < Real.log (N : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 10) hN
    rwa [Real.log_exp] at h
  have hlog0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have halpha : 1 / Real.log (N : ℝ) < 1 / 10 :=
    one_div_lt_one_div_of_lt (by norm_num) hlog
  have hnum : (0 : ℝ) < 2 / 9 - 2 * (1 / Real.log (N : ℝ)) := by linarith
  have hden : (0 : ℝ) < 2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ)) := by linarith
  have htheta0 : 0 < Real.pi * (2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
        (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ))) :=
    div_pos (mul_pos Real.pi_pos hnum) hden
  have hfrac : (2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
        (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ))) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hthetapi : Real.pi * (2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
        (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ))) < Real.pi := by
    have heq : Real.pi * (2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
          (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ))) =
        Real.pi * ((2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
          (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ)))) := by ring
    rw [heq]
    calc Real.pi * ((2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
            (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ))))
        < Real.pi * 1 := by
          apply mul_lt_mul_of_pos_left hfrac Real.pi_pos
      _ = Real.pi := mul_one _
  have hsin : 0 < Real.sin (Real.pi * (2 / 9 - 2 * (1 / Real.log (N : ℝ))) /
        (2 * ((1 / 8 : ℝ) - 1 / Real.log (N : ℝ)))) :=
    Real.sin_pos_of_pos_of_lt_pi htheta0 hthetapi
  exact ⟨hne, hnorm, hb, hba, hstar, htheta0, hthetapi, hsin, ne_of_gt hsin⟩
