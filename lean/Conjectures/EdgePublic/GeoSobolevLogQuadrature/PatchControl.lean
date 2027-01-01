import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PatchScale

noncomputable section
namespace GSQ
namespace Patch
open Set Filter Topology Metric

variable {R T W r : ℝ} {p q d : ℂ}

lemma residual_patch (R T W : ℝ) (p q : ℂ) :
    |residual R T W p q - patched R T W p q| ≤ |residual R T W p q - traceV R T p| := by
  have he : residual R T W p q - patched R T W p q =
      window 1 (p-q) * (residual R T W p q - traceV R T p) := by unfold patched; ring
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ window 1 (p-q) from bump_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (bump_le_one _)

lemma residual_out (R : ℝ) (ht : 1 ≤ T) (hw : 0 < W) (hw' : W ≤ T)
    (hp : 128*T < ‖p‖) : residual R T W p q = patched R T W p q := by
  obtain ⟨he,_⟩ := far_aux (p := p) (q := q) R ht hw hw' (.inl (by linarith))
  have hs := (field_out R (by linarith : 0 < T) (p := p) (by linarith)).2.2
  rw [he,residual,twist,spinV,hs,zero_div,zero_mul,mul_zero,sub_zero]

lemma raw_center (R : ℝ) (ht : 0 < T) (hw : 0 < W)
    (hr : 0 < r) (he : p-q = r • d) (hd : ‖d‖ = 1) :
    residual R T W p q - traceV R T p = r/W/T^2 * raw ((0,0),pack R T W r p d) := by
  have ha : ‖axis ((0,0),pack R T W r p d)‖ = 1 := by
    change ‖d + 0 - 0‖ = 1
    rwa [add_zero,sub_zero]
  simpa only [smul_zero,add_zero] using
    (rescale R ht hw hr he (0,0) (by linarith) (by linarith))

lemma micro_bound : ∃ C : ℝ, 0 < C ∧ ∀ (R T W : ℝ), 1 ≤ T → T ≤ R/8 → 0 < W → W ≤ T →
    ∀ p q : ℂ, p ≠ q → ‖p-q‖ < 2 →
    |residual R T W p q - patched R T W p q| ≤ C/W/T^2 := by
  obtain ⟨A,hA,hB⟩ := raw_bound
  refine ⟨2*A,by positivity,?_⟩
  intro R T W ht hR hw hw' p q hne hd
  have ht' := zero_lt_one.trans_le ht
  by_cases hp : 128*T < ‖p‖
  · rw [residual_out R ht hw hw' hp,sub_self,abs_zero]
    positivity
  have h := sub_ne_zero.mpr hne
  have hr := norm_pos_iff.mpr h
  have hu := ellDir_unit h
  have he : p-q = ‖p-q‖ • ellDir (p-q) := by rw [Complex.real_smul,ellDir_mul h]
  have hm := pack_mem ht hR hw hw' hr (by linarith) (le_of_not_gt hp) hu
  apply (residual_patch R T W p q).trans
  rw [raw_center R ht' hw hr he hu,abs_mul,abs_of_pos (by positivity : 0 < ‖p-q‖/W/T^2)]
  apply (mul_le_mul_of_nonneg_left (hB _ hm) (by positivity : 0 ≤ ‖p-q‖/W/T^2)).trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd.le hA.le) hw.le) (sq_nonneg _)

lemma fourth_to_cube {v C : ℝ} (hc : 0 < C) (ht : 0 < T) (hw : 0 < W) (hr : 1 ≤ r)
    (hv : r^4 * |v| ≤ C * |r/W/T^2|) :
    |v| ≤ (8*C/W/T^2)*(1+r)^(-(3:ℝ)) := by
  have hr' := zero_lt_one.trans_le hr
  have hp : (1+r)^3 ≤ 8*r^3 := by
    calc
      (1+r)^3 ≤ (2*r)^3 := by gcongr; linarith
      _ = 8*r^3 := by ring
  rw [abs_of_pos (by positivity : 0 < r/W/T^2)] at hv
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat,← div_eq_mul_inv,
    le_div_iff₀ (by positivity : 0 < (1+r)^3)]
  apply (mul_le_mul_of_nonneg_left hp (abs_nonneg v)).trans
  calc
    |v| * (8*r^3) = (8/r) * (r^4 * |v|) := by field_simp
    _ ≤ (8/r) * (C * (r/W/T^2)) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = 8*C/W/T^2 := by field_simp

lemma kernel_bound : ∃ C : ℝ, 0 < C ∧ ∀ (R T W : ℝ), 1 ≤ T → T ≤ R/8 → 0 < W → W ≤ T →
    ∀ p q : ℂ, |lapPair (patched R T W) p q| ≤ (C/W/T^2) * (1 + ‖p-q‖)^(-(3:ℝ)) := by
  obtain ⟨A,hA,hB⟩ := trim_bound
  refine ⟨8*A,by positivity,?_⟩
  intro R T W ht hR hw hw' p q
  have ht' := zero_lt_one.trans_le ht
  by_cases hh : p ∉ ball 0 (128*T) ∨ q ∉ ball 0 (128*T)
  · rw [(green_data R ht hw hw').lapPair_eq_zero p q hh,abs_zero]
    positivity
  by_cases h : ‖p-q‖ < 1
  · rw [lap_inside R T W h,abs_zero]
    positivity
  push Not at hh
  have hp := mem_ball_zero_iff.mp hh.1
  have hq := mem_ball_zero_iff.mp hh.2
  have hr := le_of_not_gt h
  have hr' := zero_lt_one.trans_le hr
  have hr'' : ‖p-q‖ ≤ 256*T := by linarith [norm_sub_le p q]
  have hne := norm_pos_iff.mp hr'
  have he : p-q = ‖p-q‖ • ellDir (p-q) := by rw [Complex.real_smul,ellDir_mul hne]
  have hu := ellDir_unit hne
  have hm := pack_mem ht hR hw hw' hr' hr'' hp.le hu
  rw [← centered_lap]
  refine fourth_to_cube hA ht' hw hr ?_
  exact hB _ hm (centered R T W) p q _ _ (centered_scale R ht' hw hr' he hu)

lemma enlarge {C M L : ℝ} (hC : 0 < C) (hCM : C ≤ M) (hL : 1 ≤ L) (T : ℝ) :
    C/L^4/T^2 ≤ M/L/T^2 := by
  have h : L ≤ L^4 := le_self_pow₀ hL (by norm_num)
  have hp := zero_lt_one.trans_le hL
  exact div_le_div_of_nonneg_right
    ((div_le_div_of_nonneg_left hC.le hp h).trans (div_le_div_of_nonneg_right hCM hp.le))
    (sq_nonneg _)

end Patch

theorem patched_proof : PatchedEstimate := by
  obtain ⟨A,hA,hf⟩ := Patch.micro_bound
  obtain ⟨B,hB,hg⟩ := Patch.kernel_bound
  refine ⟨max A B,1,by positivity, le_rfl,?_⟩
  intro R L hL hR
  have ht : 1 ≤ L^16 := one_le_pow₀ hL
  have hw : 0 < L^4 := pow_pos (zero_lt_one.trans_le hL) _
  have hw' : L^4 ≤ L^16 := pow_le_pow_right₀ hL (by norm_num)
  have hr : 0 < R := by linarith
  refine ⟨Patch.patch_ok hr ht hw hw',Patch.green_data R ht hw hw',?_,?_⟩
  · intro p q hne hd
    exact (hf R _ _ ht hR hw hw' p q hne hd).trans
      (Patch.enlarge hA (le_max_left _ _) hL _)
  · intro p q
    exact (hg R _ _ ht hR hw hw' p q).trans (mul_le_mul_of_nonneg_right
      (Patch.enlarge hB (le_max_right _ _) hL _) (by positivity))

end GSQ
