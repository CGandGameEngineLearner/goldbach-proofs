import Mathlib
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwPaletteMomentBankBound : (∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (X : ℝ) (a : Conjectures.Bsd.SeedTests.Window.Style) (h : ℝ), h ≤ 1 → 0 ≤ P.moment X a (fun z : ℝ => Real.exp (h * z)) ∧ P.moment X a (fun z : ℝ => Real.exp (h * z)) ≤ Conjectures.Bsd.SeedTests.Window.bank X) := by
  open Conjectures.Bsd.SeedTests.Window MeasureTheory Real in
    intro P X s h hh
    have bb := bank_nonneg X
    have bp (w : Style) : 0 ≤ P.b X w := mul_nonneg bb (le_trans zero_le_one (P.z_lower _))
    unfold Palette.moment
    constructor
    · exact setIntegral_nonneg measurableSet_Ioc fun z _ =>
        mul_nonneg (mul_nonneg (P.f_pos _).le (bp _)) (exp_pos _).le
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const (C := 8 * bank X)
      (hs := by rw [band,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) ?_).trans ?_
    · intro z hz
      have hz0 : 0 < z := hz.1
      have hz1 : z ≤ width := hz.2
      have ez : exp (h*z) ≤ 2 := by
        have uh : h * z ≤ width := (mul_le_mul_of_nonneg_right hh hz0.le).trans (by simpa using hz1)
        apply (exp_le_exp.mpr uh).trans
        apply (exp_bound_div_one_sub_of_interval width_pos.le (by norm_num [width])).trans
        norm_num [width]
      rw [Real.norm_eq_abs, abs_mul, Palette.fb,abs_mul,abs_of_pos (P.f_pos _),abs_of_pos (exp_pos _)]
      exact (mul_le_mul (mul_le_mul (P.f_le _) (P.abs_b X _) (abs_nonneg _) (by norm_num))
        ez (exp_pos _).le (by positivity)).trans (by linarith)
    · rw [Measure.real,band,Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [width_pos])]
      unfold width
      linarith
