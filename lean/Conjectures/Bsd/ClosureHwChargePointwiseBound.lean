import Mathlib
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwChargePointwiseBound : (∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (X d : ℝ) (a : Conjectures.Bsd.SeedTests.Window.Two), 0 ≤ X → P.charge X (-d) (Prod.swap a) = P.charge X d a ∧ 0 ≤ P.charge X d a ∧ P.charge X d a ≤ 16 * Conjectures.Bsd.SeedTests.Window.bank X ^ 2 * Conjectures.Bsd.SeedTests.Window.tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2))) := by
  open Conjectures.Bsd.SeedTests.Window MeasureTheory Real in
    intro P X d a _hX
    have hb := bank_nonneg X
    have hh (s : Style) (g : ℝ → ℝ) (cg : Continuous g) (pg : ∀ z, 0 ≤ g z) :
        0 ≤ P.moment X s g ∧ P.moment X s g ≤ 4 * bank X * (∫ z in band, g z) := by
      have nn (z : ℝ) : 0 ≤ P.fb X (P.atStyle z s) * g z :=
        mul_nonneg (mul_nonneg (P.f_pos _).le (P.b_nonneg _ _)) (pg z)
      unfold Palette.moment
      constructor
      · exact setIntegral_nonneg measurableSet_Ioc fun z _ => nn z
      have ig : IntegrableOn g band :=
        (cg.integrableOn_Icc (a := 0) (b := width)).mono_set Set.Ioc_subset_Icc_self
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall nn)
        (ig.integrable.const_mul _) (Filter.Eventually.of_forall fun z => ?_)
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        ((P.abs_fb X _).trans (by linarith))) (pg z)
    have neg (s : Style) := hh s (fun z => exp (-z/2)) (by fun_prop) (fun _ => (exp_pos _).le)
    have pos (s : Style) := hh s (fun z => exp (z/2)) (by fun_prop) (fun _ => (exp_pos _).le)
    have pn : 0 ≤ ∫ z in band, exp (z/2) :=
      setIntegral_nonneg measurableSet_Ioc fun z _ => (exp_pos _).le
    have nn : 0 ≤ ∫ z in band, exp (-z/2) :=
      setIntegral_nonneg measurableSet_Ioc fun z _ => (exp_pos _).le
    unfold Palette.charge
    constructor
    · simp only [Prod.fst_swap, Prod.snd_swap, neg_neg]
      ring
    constructor
    · exact add_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (neg _).1 (pos _).1))
        (mul_nonneg (exp_pos _).le (mul_nonneg (pos _).1 (neg _).1))
    refine (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul (neg a.1).2 (pos a.2).2 (pos a.2).1 (by positivity)) (exp_pos (d/2)).le)
      (mul_le_mul_of_nonneg_left
      (mul_le_mul (pos a.1).2 (neg a.2).2 (neg a.2).1 (by positivity)) (exp_pos (-d/2)).le)).trans ?_
    unfold tentMoment band
    exact le_of_eq (by ring)
