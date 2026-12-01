import ProfileMultiplier
import RadixEndpoints

open Real
namespace GoldbachEnergy.StripTail
theorem scale52 {N : ℝ} (hn : 0<N) (hL : 52≤Real.log N) :
    (Real.log N)^4 ≤ 0.0000374*Real.sqrt N := by
  have hb := (ExpLookup.enclosure_sound 26 134999718321905518341792904559722496 (by decide +kernel)).1
  have low : (195600000000:ℚ) ≤ (ExpLookup.enclosure 26 134999718321905518341792904559722496).lo := by decide +kernel
  have he : (195600000000:ℝ) ≤ Real.exp 26 := (by exact_mod_cast low :
    (195600000000:ℝ) ≤ ((ExpLookup.enclosure 26 134999718321905518341792904559722496).lo:ℝ)).trans (by simpa using hb)
  have hnum : (52:ℝ)^4 / Real.exp (52/2) ≤ 0.0000374 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    norm_num only [show (52:ℝ)/2=26 by norm_num]
    linarith only [he]
  have hdec := (GoldbachEnergy.profile_decay 4 (by norm_num : (0:ℝ)<52) (by norm_num) hL).trans hnum
  have root : Real.sqrt N=Real.exp (Real.log N/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn]; congr 1; ring
  rw [root]
  exact (div_le_iff₀ (Real.exp_pos _)).mp hdec
#print axioms scale52
end GoldbachEnergy.StripTail
