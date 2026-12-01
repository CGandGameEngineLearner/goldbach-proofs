import PreciseExp
import StripConstants_L0_2
import StripConstants_L0_3
open Real GoldbachEnergy
namespace GoldbachBoxes.SlabConstants
set_option maxRecDepth 16384

theorem cap8 : Real.exp (23336406250000003/500000000000000) * 4294967296 ≤ (35307223535468829677:ℝ)*(4900*(11590476562500001/250000000000000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed8) 18 ((23336406250000003/4096000000000000000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps8 (by decide +kernel)
  have eqn : (2:ℝ)^steps8.length*((((23336406250000003/4096000000000000000):ℚ):ℝ)) = (23336406250000003/500000000000000) := by norm_num [steps8]
  rw [eqn] at h
  have he : Real.exp (23336406250000003/500000000000000) ≤ ((17824779268665086648898747871662855415480241861888739475718762601760479903/95780971304118053647396689196894323976171195136475136):ℝ) := by
    simpa only [steps8,seed8,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap8
theorem cap9 : Real.exp (378357/8000) * 4294967296 ≤ (64018066534978652354:ℝ)*(4900*(23336406250000003/500000000000000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed9) 18 ((378357/65536000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps9 (by decide +kernel)
  have eqn : (2:ℝ)^steps9.length*((((378357/65536000):ℚ):ℝ)) = (378357/8000) := by norm_num [steps9]
  rw [eqn] at h
  have he : Real.exp (378357/8000) ≤ ((4149386704606547763228423505178082689817027856787293114205188095052329147/11972621413014756705924586149611790497021399392059392):ℝ) := by
    simpa only [steps9,seed9,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap9
theorem cap10 : Real.exp (9707650000000001/200000000000000) * 4294967296 ≤ (210576921509155654321:ℝ)*(4900*(378357/8000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed10) 18 ((9707650000000001/1638400000000000000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps10 (by decide +kernel)
  have eqn : (2:ℝ)^steps10.length*((((9707650000000001/1638400000000000000):ℚ):ℝ)) = (9707650000000001/200000000000000) := by norm_num [steps10]
  rw [eqn] at h
  have he : Real.exp (9707650000000001/200000000000000) ≤ ((115125988744212532031096916143283422474327887151160828303744654700181630659/95780971304118053647396689196894323976171195136475136):ℝ) := by
    simpa only [steps10,seed10,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap10
theorem cap11 : Real.exp (79651/1600) * 4294967296 ≤ (658295574802958250626:ℝ)*(4900*(9707650000000001/200000000000000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed11) 18 ((79651/13107200):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps11 (by decide +kernel)
  have eqn : (2:ℝ)^steps11.length*((((79651/13107200):ℚ):ℝ)) = (79651/1600) := by norm_num [steps11]
  rw [eqn] at h
  have he : Real.exp (79651/1600) ≤ ((49909458869616496902938932487222561285022710383872824041346694435644896869/11972621413014756705924586149611790497021399392059392):ℝ) := by
    simpa only [steps11,seed11,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap11
theorem cap12 : Real.exp (102051/2000) * 4294967296 ≤ (2063345084212930362373:ℝ)*(4900*(79651/1600)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed12) 18 ((102051/16384000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps12 (by decide +kernel)
  have eqn : (2:ℝ)^steps12.length*((((102051/16384000):ℚ):ℝ)) = (102051/2000) := by norm_num [steps12]
  rw [eqn] at h
  have he : Real.exp (102051/2000) ≤ ((1384753027158024933046461440562181046972037202473279739274789541166527959789/95780971304118053647396689196894323976171195136475136):ℝ) := by
    simpa only [steps12,seed12,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap12
theorem cap13 : Real.exp (418153/8000) * 4294967296 ≤ (6483466427706114074832:ℝ)*(4900*(102051/2000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed13) 18 ((418153/65536000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps13 (by decide +kernel)
  have eqn : (2:ℝ)^steps13.length*((((418153/65536000):ℚ):ℝ)) = (418153/8000) := by norm_num [steps13]
  rw [eqn] at h
  have he : Real.exp (418153/8000) ≤ ((1200637232433672395028173175411725413202115624884902214051036747778097758199/23945242826029513411849172299223580994042798784118784):ℝ) := by
    simpa only [steps13,seed13,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap13
theorem cap14 : Real.exp (214051/4000) * 4294967296 ≤ (20420900907074360666815:ℝ)*(4900*(418153/8000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed14) 18 ((214051/32768000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps14 (by decide +kernel)
  have eqn : (2:ℝ)^steps14.length*((((214051/32768000):ℚ):ℝ)) = (214051/4000) := by norm_num [steps14]
  rw [eqn] at h
  have he : Real.exp (214051/4000) ≤ ((16656021521636829516746766467029203195451765571285028048166737962770366271279/95780971304118053647396689196894323976171195136475136):ℝ) := by
    simpa only [steps14,seed14,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap14
theorem cap15 : Real.exp (438051/8000) * 4294967296 ≤ (64465330514098328038126:ℝ)*(4900*(214051/4000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed15) 18 ((438051/65536000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps15 (by decide +kernel)
  have eqn : (2:ℝ)^steps15.length*((((438051/65536000):ℚ):ℝ)) = (438051/8000) := by norm_num [steps15]
  rw [eqn] at h
  have he : Real.exp (438051/8000) ≤ ((7220724270282320497305232050706887674125969698612870472704800899127048285917/11972621413014756705924586149611790497021399392059392):ℝ) := by
    simpa only [steps15,seed15,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap15
end GoldbachBoxes.SlabConstants
