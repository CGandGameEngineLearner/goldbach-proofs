import Mathlib

theorem Conjectures.EdgePublic.GeoOddLayerLogarithmicWidth : (by
  classical
  exact (∃ C S₀ : ℝ, 0 < C ∧ 1 < S₀ ∧ ∀ S L : ℝ, S₀ ≤ S → 0 ≤ L →
 S^2*3^(-L)=1+L →
 |L-(2*Real.log S/Real.log 3-Real.log (Real.log S/Real.log 3)/Real.log 3)| ≤ C)) := by

  have hp : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h3 : 0 < Real.log 3 := by linarith
  refine ⟨1,3,by norm_num,by norm_num,?_⟩
  intro S L hs hl he
  have sp : 0 < S := by linarith
  have lp : 0 < 1 + L := by linarith
  have eq := congrArg Real.log he
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow (by norm_num)] at eq
  norm_num at eq
  let a := Real.log S / Real.log 3
  have aa : a * Real.log 3 = Real.log S := div_mul_cancel₀ _ h3.ne'
  have a1 : 1 ≤ a := (le_div_iff₀ h3).mpr (by simpa using Real.log_le_log (by norm_num) hs)
  have ap : 0 < a := by linarith
  have ha : a ≤ 1 + L := by
    apply le_of_mul_le_mul_right _ h3
    nlinarith [Real.log_le_sub_one_of_pos lp]
  have hb : 1 + L ≤ 3*a := by
    apply le_of_mul_le_mul_right _ h3
    nlinarith [Real.log_nonneg (show 1 ≤ 1+L by linarith)]
  have hlog := Real.log_le_log lp hb
  rw [Real.log_mul (by norm_num) ap.ne'] at hlog
  change |L - (2 * Real.log S / Real.log 3 - Real.log a / Real.log 3)| ≤ 1
  rw [abs_le]
  constructor
  · field_simp
    linarith
  · field_simp
    linarith [Real.log_le_log ap ha]
