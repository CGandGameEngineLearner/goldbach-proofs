import RadixEndpoints
import Mathlib.Tactic
open Real
namespace GoldbachBoxes

theorem eighth_edge_lt_log : (11590476562500001/250000000000000:ℝ) < Real.log 136370381323432711327 := by
  let x : ℚ := 11590476562500001/250000000000000
  have h := (ExpLookup.enclosure_sound x 240724780177561211643028130220581740 (by decide +kernel)).2
  have top : (ExpLookup.enclosure x 240724780177561211643028130220581740).hi < (136370381323432711327:ℚ) := by decide +kernel
  have he : Real.exp (x:ℝ) < (136370381323432711327:ℝ) :=
    h.trans_lt (by exact_mod_cast top)
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  simpa [x] using he

theorem eighth_edge_window : 126.2 * Real.sqrt (136370381323432711327:ℝ) + 2 ≤ 1473734947652 := by
  have hs : Real.sqrt (136370381323432711327:ℝ) ≤ (1473734947652-2)/126.2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith only [hs]

#print axioms eighth_edge_lt_log
#print axioms eighth_edge_window
end GoldbachBoxes
