import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Params

/- Adapted for the quarter exponent from BH04.SparseChaos2B by @kyndexx
   (commit be9ab8b43, Apache 2.0). -/
noncomputable section
namespace Quarter
open BH04 Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

private lemma blk_ratio_kill {c l : ℕ} {u1 uc eta sqL : ℝ}
    (hlc : l ≤ c) (hu1 : 1 ≤ u1) (huc_pos : 0 < uc) (heta : 0 < eta) (heta1 : eta ≤ 1)
    (_hsq_pos : 0 < sqL) (huc_ge : (16 : ℝ) ^ (c + 1) * u1 / eta ≤ uc)
    (hsq_ge : 10 ^ 25 * uc / eta ≤ sqL) :
    (1 / eta) * u1 * (4 / sqL) ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + 1) := by
  have hu1p : 0 < u1 := lt_of_lt_of_le zero_lt_one hu1
  have hu_le : (16 : ℝ) ^ (c + 1) * u1 ≤ uc :=
    (le_div_self (by positivity) heta heta1).trans huc_ge
  have h1 : (1 / eta) * u1 * (4 / sqL) ≤ 4 / (10 ^ 25 * (16 : ℝ) ^ (c + 1)) := by
    calc (1 / eta) * u1 * (4 / sqL) = 4 * (u1 / eta) / sqL := by ring
      _ ≤ 4 * (u1 / eta) / (10 ^ 25 * uc / eta) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
      _ = 4 * u1 / (10 ^ 25 * uc) := by field_simp [heta.ne']
      _ ≤ 4 * u1 / (10 ^ 25 * ((16 : ℝ) ^ (c + 1) * u1)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hu_le (by norm_num))
      _ = 4 / (10 ^ 25 * (16 : ℝ) ^ (c + 1)) := by field_simp [hu1p.ne']
  refine h1.trans ?_
  have hpow : (8 : ℝ) ^ (l + 1) ≤ (16 : ℝ) ^ (c + 1) :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (8 : ℝ) ≤ 16) (l + 1)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [one_div_pow, show (1 / 2 : ℝ) * (1 / (8 : ℝ) ^ (l + 1)) = 1 / (2 * (8 : ℝ) ^ (l + 1)) by ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h16p : (0 : ℝ) < (16 : ℝ) ^ (c + 1) := pow_pos (by norm_num) _
  calc 4 * (2 * (8 : ℝ) ^ (l + 1)) = 8 * (8 : ℝ) ^ (l + 1) := by ring
    _ ≤ 8 * (16 : ℝ) ^ (c + 1) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ 1 * (10 ^ 25 * (16 : ℝ) ^ (c + 1)) := by linarith

/-- Main ratio helper for Case A (`l ≥ C2Blk * (k + 1)`, all `r ≥ 0`) and Case B (`l < C2Blk * (k + 1)`, `r ≥ 1`). -/
lemma blk_ratio_AB {k l r : ℕ}
    (hl1 : 1 ≤ l) (hAB : C2Blk * (k + 1) ≤ l ∨ 1 ≤ r) :
    (refLog k) ^ (-(r : ℝ) / 2) *
      (217 * Real.sqrt (((k + 1 : ℕ) : ℝ) / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l /
      (etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)) ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) := by
  have hlog : logThresholdBlk k ≤ refLog k := le_max_right ..
  set L : ℝ := refLog k
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hL_ge : 40000 ≤ L := cut_large k
  have hL_pos : 0 < L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have he0 : 0 < etaScaleBlk k := etaScaleBlk_pos k
  have he1 : 1 ≤ 1 / etaScaleBlk k := by
    unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  have hsqrtL_ge : 10 ^ 25 * (uCutBlk k) ^ 2 * kp ^ 26 / (etaScaleBlk k) ^ 2 ≤ Real.sqrt L := by
    refine (Real.sqrt_sq (by have := uCutBlk_ge1 k; positivity)).symm.le.trans (Real.sqrt_le_sqrt ?_)
    have heq : (10 ^ 25 * (uCutBlk k) ^ 2 * kp ^ 26 / (etaScaleBlk k) ^ 2) ^ 2 = logThresholdBlk k := by
      unfold logThresholdBlk; ring
    rw [heq]; exact hlog
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have h4L : 4 / Real.sqrt L ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hsqrtL_pos (by norm_num)]
    have : 200 ≤ Real.sqrt L := (Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 200)).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
    linarith
  have hrew : L ^ (-(r : ℝ) / 2) * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l /
      (etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)) =
      (1 / etaScaleBlk k) * (4 * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ))) ^ l * (4 / Real.sqrt L) ^ r := by
    have h4 : (1 / 4 : ℝ) ^ (l + r) * (4 : ℝ) ^ (l + r) = 1 := by rw [← mul_pow]; norm_num
    have hLr : L ^ (-(r : ℝ) / 2) = (Real.sqrt L)⁻¹ ^ r := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL_pos.le, ← Real.rpow_natCast _ r, ← Real.rpow_mul hL_pos.le]; congr 1; ring
    have h4inv : ((1 / 4 : ℝ) ^ (l + r))⁻¹ = (4 : ℝ) ^ l * (4 : ℝ) ^ r :=
      inv_eq_of_mul_eq_one_right (by rwa [← pow_add])
    rw [hLr, mul_pow, show (4 / Real.sqrt L) ^ r = (4 : ℝ) ^ r / (Real.sqrt L) ^ r from div_pow _ _ _,
      show (Real.sqrt L)⁻¹ ^ r = ((Real.sqrt L) ^ r)⁻¹ by rw [inv_pow],
      div_eq_mul_inv, mul_inv, h4inv]
    ring
  rw [hrew]
  by_cases hA : C2Blk * (k + 1) ≤ l
  · -- Case A: `l ≥ 10^8 * kp`, all `r ≥ 0`
    have hl_ge : (10 : ℝ) ^ 8 * kp ≤ (l : ℝ) := by
      have : ((C2Blk * (k + 1) : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hA
      simpa only [C2Blk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using this
    have hsq_sm : Real.sqrt (kp / (l : ℝ)) ≤ 1 / 10 ^ 4 := by
      have h1 : kp / (l : ℝ) ≤ (1 / 10 ^ 4 : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; norm_num; linarith
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by norm_num))
    have hbase_l : 4 * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ≤ 1 / 10 := by linarith
    have heta_pow : 1 / etaScaleBlk k ≤ (1 / 2 : ℝ) * (5 / 4 : ℝ) ^ l := by
      have h1 : 1 / etaScaleBlk k = 400 * (2 : ℝ) ^ (k + 2) := by unfold etaScaleBlk; rw [one_div, one_div, inv_inv]
      have h2 : 2 * (400 * (2 : ℝ) ^ (k + 2)) ≤ (2 : ℝ) ^ (12 * (k + 1)) := by
        calc _ = 800 * (2 : ℝ) ^ (k + 2) := by ring
          _ ≤ (2 : ℝ) ^ 10 * (2 : ℝ) ^ (k + 2) := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (k + 12) := by rw [← pow_add]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (12 * (k + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (2 : ℝ) ^ (12 * (k + 1)) ≤ (5 / 4 : ℝ) ^ l := by
        have h2_54 : (2 : ℝ) ≤ (5 / 4 : ℝ) ^ 4 := by norm_num
        calc (2 : ℝ) ^ (12 * (k + 1)) ≤ ((5 / 4 : ℝ) ^ 4) ^ (12 * (k + 1)) := pow_le_pow_left₀ (by norm_num) h2_54 _
          _ = (5 / 4 : ℝ) ^ (48 * (k + 1)) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (5 / 4 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) (by unfold C2Blk at hA; omega)
      rw [h1]; linarith
    calc _ ≤ ((1 / 2 : ℝ) * (5 / 4 : ℝ) ^ l) * (1 / 10 : ℝ) ^ l * (1 / 16 : ℝ) ^ r := by gcongr
      _ = (1 / 2 : ℝ) * ((5 / 4 : ℝ) * (1 / 10 : ℝ)) ^ l * (1 / 16 : ℝ) ^ r := by rw [mul_pow]; ring
      _ ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ l * (1 / 8 : ℝ) ^ r :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) l) (by norm_num))
            (pow_le_pow_left₀ (by norm_num) (by norm_num) r) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) := by rw [mul_assoc, ← pow_add]
  · -- Case B: `l < C2Blk * (k + 1)` and `r ≥ 1`
    have hr1 : 1 ≤ r := hAB.resolve_left hA
    have hl_lt : l ≤ C2Blk * (k + 1) := by omega
    have hsq_le : Real.sqrt (kp / (l : ℝ)) ≤ kp := by
      have h1 : kp / (l : ℝ) ≤ kp ^ 2 := (div_le_self (by positivity) (by exact_mod_cast hl1)).trans (le_self_pow₀ hkp1 (by norm_num))
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
    have hu1_bd : (4 * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ))) ^ l ≤ u1Blk k := by
      rw [u1Blk_eq]
      calc _ ≤ (4 * (217 * kp + 1)) ^ l := pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) l
        _ ≤ (10 ^ 3 * kp) ^ l := pow_le_pow_left₀ (by positivity) (by linarith) l
        _ ≤ (10 ^ 3 * kp) ^ (C2Blk * (k + 1)) := pow_le_pow_right₀ (by linarith) hl_lt
    have huc_ge : (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k ≤ uCutBlk k := by
      rw [uCutBlk_eq]
      exact le_self_pow₀ (by
        calc (1 : ℝ) ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k * (1 / etaScaleBlk k) :=
              one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (u1Blk_ge1 k)) he1
          _ = _ := by ring) (by norm_num)
    have hkill : (1 / etaScaleBlk k) * u1Blk k * (4 / Real.sqrt L) ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + 1) := by
      have hsq_in : 10 ^ 25 * uCutBlk k / etaScaleBlk k ≤
          10 ^ 25 * (uCutBlk k) ^ 2 * kp ^ 26 / (etaScaleBlk k) ^ 2 := by
        have h1' : uCutBlk k ≤ (uCutBlk k) ^ 2 := le_self_pow₀ (uCutBlk_ge1 k) (by norm_num)
        have h2' : (1 : ℝ) ≤ kp ^ 26 := one_le_pow₀ hkp1
        have h3' : (etaScaleBlk k)⁻¹ ≤ ((etaScaleBlk k) ^ 2)⁻¹ := by
          have := le_self_pow₀ he1 (by norm_num : 2 ≠ 0)
          rwa [one_div, inv_pow] at this
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hA : 10 ^ 25 * uCutBlk k ≤ 10 ^ 25 * (uCutBlk k) ^ 2 * kp ^ 26 := by
          have := mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 10 ^ 25)
          have hnn : 0 ≤ 10 ^ 25 * (uCutBlk k) ^ 2 := by positivity
          linarith [mul_le_mul_of_nonneg_left h2' hnn]
        exact mul_le_mul hA h3' (inv_nonneg.mpr he0.le) (by positivity)
      have he_le1 : etaScaleBlk k ≤ 1 := by
        unfold etaScaleBlk; rw [div_le_one (by positivity)]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
      exact blk_ratio_kill hl_lt (u1Blk_ge1 k) (lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k))
        he0 he_le1 hsqrtL_pos huc_ge (hsq_in.trans hsqrtL_ge)
    have hpow_r : (4 / Real.sqrt L) ^ r = (4 / Real.sqrt L) * (4 / Real.sqrt L) ^ (r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]
      ring
    rw [hpow_r]
    calc _ ≤ (1 / etaScaleBlk k) * u1Blk k * ((4 / Real.sqrt L) * (4 / Real.sqrt L) ^ (r - 1)) := by gcongr
      _ = ((1 / etaScaleBlk k) * u1Blk k * (4 / Real.sqrt L)) * (4 / Real.sqrt L) ^ (r - 1) := by ring
      _ ≤ ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + 1)) * (1 / 8 : ℝ) ^ (r - 1) :=
          mul_le_mul hkill (pow_le_pow_left₀ (by positivity) (by linarith) (r - 1)) (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) := by rw [mul_assoc, ← pow_add]; congr 2; omega

end Quarter
