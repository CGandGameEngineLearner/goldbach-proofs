import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC03ext5d
open MeasureTheory Filter Conjectures.Bsd.SeedC03

theorem Conjectures.Bsd.ClosureSlawCallLip : (∀ (a : Conjectures.Bsd.SeedC03.SLaw) (s t : ℝ), |a.call s - a.call t| ≤ a.mass * |s - t|) := by
  intro a s t
  have hi (r : ℝ) : Integrable (fun x => max (x-r) 0) a.μ :=
    (a.integrable.sub (integrable_const r)).sup (integrable_const 0)
  unfold SLaw.call SLaw.mass
  rw [← integral_sub (hi s) (hi t)]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _ : ℝ, |s-t| ∂a.μ := by
      apply integral_mono ((hi s).sub (hi t)).abs (integrable_const _)
      intro x
      change |max (x-s) 0 - max (x-t) 0| ≤ |s-t|
      rw [abs_le]
      simp only [max_def]
      split_ifs <;> constructor <;> linarith [le_abs_self (s-t),neg_le_abs (s-t)]
    _ = _ := by rw [integral_const, smul_eq_mul]
