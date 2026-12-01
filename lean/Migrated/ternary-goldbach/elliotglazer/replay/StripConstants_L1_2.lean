import PreciseExp
import StripConstants_L0_4
open Real GoldbachEnergy
namespace GoldbachBoxes.SlabConstants
set_option maxRecDepth 16384

theorem cap16 : Real.exp (56/1) * 4294967296 ≤ (203946384831388065718667:ℝ)*(4900*(438051/8000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed16) 18 ((7/1024):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps16 (by decide +kernel)
  have eqn : (2:ℝ)^steps16.length*((((7/1024):ℚ):ℝ)) = (56/1) := by norm_num [steps16]
  rw [eqn] at h
  have he : Real.exp (56/1) ≤ ((200341178165606815061051804872880226649303351461206570885003357029517840910319/95780971304118053647396689196894323976171195136475136):ℝ) := by
    simpa only [steps16,seed16,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
end GoldbachBoxes.SlabConstants
