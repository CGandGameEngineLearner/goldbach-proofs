import Conjectures.Collatz.DriftArcCoverage.Base

/-! The short arcs in one dyadic shell are pairwise disjoint, even
across the cut of the unit circle.  In increasing order the right
endpoint of the last arc is no later than the first left endpoint
translated by one. -/
namespace DAC
open Finset CollatzDriftPairs DWB

private theorem phase_le {x y : ℕ} (hx : 0 < x) (h : x ≤ y) :
    phase x ≤ phase y :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (by exact_mod_cast h)) log_two_pos.le

private theorem phase_dbl {x : ℕ} (hx : 0 < x) : phase (2*x) = 1 + phase x := by
  unfold phase
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity), add_div, div_self log_two_pos.ne']

private theorem layer_lt {j x y : ℕ} {a : ℝ}
    (hx : 2^j ≤ x ∧ x < 2^(j+1)) (hy : 2^j ≤ y ∧ y < 2^(j+1))
    (px : Int.fract (a - phase (3*x)) < slope x)
    (py : Int.fract (a - phase (3*y)) < slope y) (h : x < y) : False := by
  have hp : 0 < (2:ℕ)^j := by positivity
  rw [pow_succ] at hy
  have hxy := phase_le (x:=3*x+1) (y:=3*y) (by omega) (by omega)
  have hyx := phase_le (x:=3*y+1) (y:=2*(3*x)) (by omega) (by omega)
  rw [phase_dbl (by omega)] at hyx
  have ux := Int.floor_le (a - phase (3*x))
  have uy := Int.floor_le (a - phase (3*y))
  unfold CollatzDriftPairs.slope Int.fract at px py
  have hi : ⌊a - phase (3*y)⌋ < ⌊a - phase (3*x)⌋ := by
    exact_mod_cast (show (⌊a - phase (3*y)⌋ : ℝ) < (⌊a - phase (3*x)⌋ : ℝ) by linarith)
  have hj : ⌊a - phase (3*x)⌋ < ⌊a - phase (3*y)⌋ + 1 := by
    exact_mod_cast (show (⌊a - phase (3*x)⌋ : ℝ) < (⌊a - phase (3*y)⌋ : ℝ) + 1 by linarith)
  omega

theorem same_layer {j x y : ℕ} {a : ℝ}
    (hx : 2^j ≤ x ∧ x < 2^(j+1)) (hy : 2^j ≤ y ∧ y < 2^(j+1))
    (px : Int.fract (a - phase (3*x)) < slope x)
    (py : Int.fract (a - phase (3*y)) < slope y) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact (layer_lt hx hy px py h).elim
  · exact h
  · exact (layer_lt hy hx py px h).elim
end DAC
