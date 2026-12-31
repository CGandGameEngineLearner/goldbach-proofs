import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.Terminal
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxSetup

/- SPDX-License-Identifier: Apache-2.0
Based on Liam Price's Erdős problem 89, as adapted to 4.36.0 by Goldbach.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
The reciprocal-prime sum now uses only the red-blue distance count.
-/

noncomputable section
open Finset Real Filter
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Rotation.Signal.Wide.Terminal
open Motion Progress Growth Descent Initial Erdos89.FinitePlace
open Erdos89.Spatial NumberField Erdos89.Lattice
open scoped nonZeroDivisors

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_abundance :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, BiConditions P F t →
      W P.card - 326*t ≤ volume (Main P F t) := by
  filter_upwards [cross_terminal_count,eventually_ge_atTop (4:ℝ)] with t he ht' P F hp
  obtain ⟨T,ht⟩ := select F (L P.card) (exp (100*t))
  have h : passingRate T * √(L P.card) ≤ exp (163*t) := by
    apply le_of_mul_le_mul_right _ hp.npos
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (he hp.room hp.many hp.space hp.deg hp.nonreal
      hp.red_sub hp.blue_sub (hp.area ht') ht) (sqrt_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp.count (exp_pos _).le)
  have hh := log_le_log (mul_pos (omega_pos T) (sqrt_pos_of_pos hp.Lpos)) h
  rw [log_mul (omega_pos T).ne' (sqrt_pos_of_pos hp.Lpos).ne',
    log_sqrt hp.Lpos.le,passingRate,log_exp,log_exp] at hh
  rw [Main,half_volume ht,W]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_abundant :
    ∀ᶠ t : ℝ in atTop, ∀ {P : Finset ℂ} {F : StableField}, BiConditions P F t →
      Abundant P F t := by
  filter_upwards [bi_abundance,scale_event,eventually_ge_atTop 1] with t hm hsc ht P F hp
  have sc := hsc P hp.space
  have hb : exp (100*t) ≤ exp (1000*t) := exp_le_exp.mpr (by linarith)
  have hr : Range (Main P F t) (L P.card) (exp (100*t)) := swap_range F (L P.card) _
  refine ⟨ht,sc,?_,hp.upper (le_trans sc.high hb) (swap_range F (L P.card) _)
    ((exp_le_exp.mpr (by linarith)).trans hp.space)⟩
  have hu := raise_bound (hp.room.interval sc.high hr) hb
  rw [← tests_raise (by linarith)] at hu
  have hl := log_le_log (omega_pos _) hu
  rw [log_mul (omega_pos _).ne' (by positivity),log_mul (exp_pos _).ne' (by positivity),
    log_div (exp_pos _).ne' (exp_pos _).ne',passingRate,passingRate,
    log_exp,log_exp,log_exp,log_exp,log_exp] at hl
  linarith [hm hp]

end Erdos89.Rotation.Signal.Wide.Terminal
end
