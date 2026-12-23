import Mathlib
import Conjectures.Bsd.ClosureHwCelltestsRadial.Part1
import Conjectures.Goldbach.BsdClosureExportArithTests

theorem Conjectures.Bsd.ClosureHwPaletteBandMassMean : (∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (a : Conjectures.Bsd.SeedTests.Window.Style), MeasureTheory.integral (MeasureTheory.volume.restrict Conjectures.Bsd.SeedTests.Window.band) (fun x : ℝ => P.f (P.atStyle x a).1) = Conjectures.Bsd.SeedTests.Window.width) := by
  open Conjectures.Bsd.SeedTests.Window MeasureTheory Real in
    intro P a
    let g : ℝ → ℝ := fun x => P.f (P.wrap (x + a.1))
    have pg : Function.Periodic g P.period := by
      intro x
      unfold g
      rw [add_right_comm x P.period a.1]
      exact congrArg P.f (toIocMod_periodic P.period_pos 0 _)
    have mg : Measurable g := P.meas_f.comp
      (P.measurable_wrap.comp (measurable_id.add_const _))
    have ig (u v : ℝ) : IntervalIntegrable g volume u v := by
      rw [intervalIntegrable_iff]
      let _ : IsFiniteMeasure (volume.restrict (Set.uIoc u v)) := by
        constructor
        rw [Measure.restrict_apply_univ, Set.uIoc, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top
      exact intable_c mg.aestronglyMeasurable 2 (fun x => by
        unfold g
        rw [abs_of_pos (P.f_pos _)]
        exact P.f_le _)
    have one : (∫ x in (0 : ℝ)..P.period, g x) = P.period := by
      have m : (∫ x, g x ∂P.unif) = 1 := by
        unfold g
        simp_rw [add_comm _ a.1]
        exact (P.int_rotate a.1 P.f).trans P.int_f
      rw [P.int_unif, ← div_eq_inv_mul, div_eq_iff P.period_pos.ne', one_mul] at m
      exact m
    have many (k : ℕ) : (∫ x in (0 : ℝ)..(k:ℝ)*P.period, g x) = (k:ℝ)*P.period := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, add_mul, one_mul,
          ← intervalIntegral.integral_add_adjacent_intervals
            (ig 0 (k*P.period)) (ig (k*P.period) (k*P.period + P.period)),
          ih, pg.intervalIntegral_add_eq _ 0, zero_add, one]
    have last := many P.n
    have h : (P.n:ℝ) * P.period = width := by
      unfold Palette.period
      exact mul_div_cancel₀ _ (show (P.n:ℝ) ≠ 0 by exact_mod_cast P.np.ne')
    rw [h, intervalIntegral.integral_of_le width_pos.le] at last
    exact last
