import PreciseExp
import StripConstants_L0_0
import StripConstants_L0_1
open Real GoldbachEnergy
namespace GoldbachBoxes.SlabConstants
set_option maxRecDepth 16384

theorem cap0 : Real.exp (356341/8000) * 4294967296 ≤ (27049498561804880539:ℝ)*(900*(22221/500)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed0) 18 ((356341/65536000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps0 (by decide +kernel)
  have eqn : (2:ℝ)^steps0.length*((((356341/65536000):ℚ):ℝ)) = (356341/8000) := by norm_num [steps0]
  rw [eqn] at h
  have he : Real.exp (356341/8000) ≤ ((2117851397437476634730851748323216757458235708327558388017685994668990679/95780971304118053647396689196894323976171195136475136):ℝ) := by
    simpa only [steps0,seed0,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap0
theorem cap1 : Real.exp (8928649999999999/200000000000000) * 4294967296 ≤ (29643620947247761395:ℝ)*(900*(356341/8000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed1) 18 ((8928649999999999/1638400000000000000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps1 (by decide +kernel)
  have eqn : (2:ℝ)^steps1.length*((((8928649999999999/1638400000000000000):ℚ):ℝ)) = (8928649999999999/200000000000000) := by norm_num [steps1]
  rw [eqn] at h
  have he : Real.exp (8928649999999999/200000000000000) ≤ ((2342051097853344330352181613762644834045274531728276785899151335355197039/95780971304118053647396689196894323976171195136475136):ℝ) := by
    simpa only [steps1,seed1,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap1
theorem cap2 : Real.exp (89689/2000) * 4294967296 ≤ (35926344640661350197:ℝ)*(900*(8928649999999999/200000000000000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed2) 18 ((89689/16384000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps2 (by decide +kernel)
  have eqn : (2:ℝ)^steps2.length*((((89689/16384000):ℚ):ℝ)) = (89689/2000) := by norm_num [steps2]
  rw [eqn] at h
  have he : Real.exp (89689/2000) ≤ ((1432082820512035110876905194798528794466338475509992066046634408167200363/47890485652059026823698344598447161988085597568237568):ℝ) := by
    simpa only [steps2,seed2,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap2
theorem cap3 : Real.exp (45247/1000) * 4294967296 ≤ (52771936341614418847:ℝ)*(900*(89689/2000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed3) 18 ((45247/8192000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps3 (by decide +kernel)
  have eqn : (2:ℝ)^steps3.length*((((45247/8192000):ℚ):ℝ)) = (45247/1000) := by norm_num [steps3]
  rw [eqn] at h
  have he : Real.exp (45247/1000) ≤ ((2141764243878084310967226847558119968599064945228145527407276788723368763/47890485652059026823698344598447161988085597568237568):ℝ) := by
    simpa only [steps3,seed3,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap3
theorem cap4 : Real.exp (91299/2000) * 4294967296 ≤ (76152496461626325065:ℝ)*(900*(45247/1000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed4) 18 ((91299/16384000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps4 (by decide +kernel)
  have eqn : (2:ℝ)^steps4.length*((((91299/16384000):ℚ):ℝ)) = (91299/2000) := by norm_num [steps4]
  rw [eqn] at h
  have he : Real.exp (91299/2000) ≤ ((1601567315329760332277929302237716688765886242171886045638149552752821293/23945242826029513411849172299223580994042798784118784):ℝ) := by
    simpa only [steps4,seed4,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap4
theorem cap5 : Real.exp (11513/250) * 4294967296 ≤ (109926583955950617590:ℝ)*(900*(91299/2000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed5) 18 ((11513/2048000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps5 (by decide +kernel)
  have eqn : (2:ℝ)^steps5.length*((((11513/2048000):ℚ):ℝ)) = (11513/250) := by norm_num [steps5]
  rw [eqn] at h
  have he : Real.exp (11513/250) ≤ ((9580953171159895518211183520698930356346649557191337019543364354692571419/95780971304118053647396689196894323976171195136475136):ℝ) := by
    simpa only [steps5,seed5,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap5
theorem cap6 : Real.exp (2957213/64000) * 4294967296 ≤ (22751767460671157288:ℝ)*(4900*(46051/1000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed6) 18 ((2957213/524288000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps6 (by decide +kernel)
  have eqn : (2:ℝ)^steps6.length*((((2957213/524288000):ℚ):ℝ)) = (2957213/64000) := by norm_num [steps6]
  rw [eqn] at h
  have he : Real.exp (2957213/64000) ≤ ((11181159876180720454333903076764947661743247441889539286572144336747286751/95780971304118053647396689196894323976171195136475136):ℝ) := by
    simpa only [steps6,seed6,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap6
theorem cap7 : Real.exp (11590476562500001/250000000000000) * 4294967296 ≤ (26222452369949954841:ℝ)*(4900*(2957213/64000)^4) := by
  have h := squares_sound (exp_seed_order (b:=seed7) 18 ((11590476562500001/2048000000000000000):ℚ) (by decide) (by decide +kernel) (by decide +kernel)) steps7 (by decide +kernel)
  have eqn : (2:ℝ)^steps7.length*((((11590476562500001/2048000000000000000):ℚ):ℝ)) = (11590476562500001/250000000000000) := by norm_num [steps7]
  rw [eqn] at h
  have he : Real.exp (11590476562500001/250000000000000) ≤ ((13061687580271345087215770849131740920519402525952987529731659013654112433/95780971304118053647396689196894323976171195136475136):ℝ) := by
    simpa only [steps7,seed7,finalBounds,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using h.2
  exact (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 4294967296)).trans (by norm_num)
#print axioms cap7
end GoldbachBoxes.SlabConstants
