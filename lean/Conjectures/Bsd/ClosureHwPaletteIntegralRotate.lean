import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

/-!
Proof adapted from openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2,
OAI/NumberTheory/RankCircuits/Window/Cell/Palette.lean (Apache-2.0),
and the verified port by luming77, ClosureHwCelltestsRadial/Part1.lean,
at Goldbach-Proofs commit 2bc6dd772f25b283ad1b913a413e4ebc7b2012a4.
Only the permitted definitions are imported.
-/

open Filter MeasureTheory Real
open scoped Topology
open Conjectures.Bsd.SeedTests.Window

theorem Conjectures.Bsd.ClosureHwPaletteIntegralRotate :
    (∀ (P : Conjectures.Bsd.SeedTests.Window.Palette) (t : ℝ) (f : ℝ → ℝ), MeasureTheory.integral P.unif (fun x => f (P.wrap (t + x))) = MeasureTheory.integral P.unif f) := by
  intro P t f
  have hu (g : ℝ → ℝ) :
      ∫ x, g x ∂P.unif = P.period⁻¹ * ∫ x in (0 : ℝ)..P.period, g x := by
    rw [Palette.unif, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal P.period_pos.le, smul_eq_mul,
      intervalIntegral.integral_of_le P.period_pos.le]
  have hp : Function.Periodic (fun x => f (P.wrap x)) P.period :=
    fun x => congrArg f (toIocMod_periodic P.period_pos 0 x)
  rw [hu, hu, intervalIntegral.integral_comp_add_left (fun x => f (P.wrap x)), add_zero,
    hp.intervalIntegral_add_eq _ 0, zero_add,
    intervalIntegral.integral_of_le P.period_pos.le,
    intervalIntegral.integral_of_le P.period_pos.le]
  exact congrArg (_ * ·) (setIntegral_congr_fun measurableSet_Ioc
    (fun x hx => congrArg f (show P.wrap x = x from
      (toIocMod_eq_self P.period_pos).mpr (by simpa using hx))))
