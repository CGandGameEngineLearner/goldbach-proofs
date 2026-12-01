import RadixEndpoints
import Mathlib.Tactic
open Real
namespace GoldbachBoxes

theorem first_edge_lt_log : (356341/8000:ℝ) < Real.log 22111400298009096324 := by
  let x : ℚ := 356341/8000
  have h := (ExpLookup.enclosure_sound x 231278531858394876497273199056327278 (by decide +kernel)).2
  have top : (ExpLookup.enclosure x 231278531858394876497273199056327278).hi < (22111400298009096324:ℚ) := by decide +kernel
  have he : Real.exp (x:ℝ) < (22111400298009096324:ℝ) :=
    h.trans_lt (by exact_mod_cast top)
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  simpa [x] using he

theorem first_edge_window : 126.2 * Real.sqrt (22111400298009096324:ℝ) + 2 ≤ 593427240836 := by
  have hs : Real.sqrt (22111400298009096324:ℝ) ≤ (593427240836-2)/126.2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith only [hs]

#print axioms first_edge_lt_log
#print axioms first_edge_window
end GoldbachBoxes
