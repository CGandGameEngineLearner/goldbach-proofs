import Mathlib
import Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgRewire
import Conjectures.EdgePublic.TothBridgeContactMeasures.ContactWeightsH

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel PoissonInsertion NearestArcPrep NearestArcTail BoxReconnectQ25
open LocalRateAndBoxQ3 CutSegmentQ26 BallDecouplingQ31 WindowGoodEventQ31 WindowParamsQ31
open SparsityBootstrap BoxVarianceQ5 CycleWindowPrep CycleWindowQ14
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgBridgePrep
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgRewire
open Conjectures.EdgePublic.TothBridgeContactMeasures.LocalRates
open Conjectures.EdgePublic.TothBridgeContactMeasures.ContactWeightsC
open Conjectures.EdgePublic.TothBridgeContactMeasures.ContactWeightsH

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma clog_pow4_div_le {k : ℕ} (hk : 16 ≤ k) :
    ((Nat.clog 2 (k + 1) : ℝ) ^ 4) / (k : ℝ) ≤ 131072 / Real.sqrt (k : ℝ) := by
  set c := Nat.clog 2 (k + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hc_pos : 1 ≤ c := by
    have : 1 < k + 1 := by omega
    exact Nat.clog_pos (by norm_num) this
  have h2c_le : (2 : ℝ) ^ c ≤ 4 * (k : ℝ) := by
    have hlt : 2 ^ (c - 1) < k + 1 := by
      by_contra hle; push Not at hle
      have hcl : c ≤ c - 1 := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
      omega
    have hle_nat : 2 ^ c ≤ 4 * k := by
      have hpow : 2 ^ c = 2 * 2 ^ (c - 1) := by
        conv_lhs => rw [show c = (c - 1) + 1 by omega, pow_succ']
      omega
    exact_mod_cast hle_nat
  have hpow8 : (c : ℝ) ^ 8 ≤ (16 : ℝ) ^ 8 * (2 : ℝ) ^ c := by
    have h1 : (c : ℝ) / 16 ≤ Real.exp ((c : ℝ) / 16) := by
      linarith [Real.add_one_le_exp ((c : ℝ) / 16)]
    have h2 : ((c : ℝ) / 16) ^ 8 ≤ (Real.exp ((c : ℝ) / 16)) ^ 8 :=
      pow_le_pow_left₀ (by positivity) h1 8
    have h3 : (Real.exp ((c : ℝ) / 16)) ^ 8 = (Real.exp (1 / 2 : ℝ)) ^ c := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
    have h4 : (Real.exp (1 / 2 : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
      pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two c
    rw [div_pow] at h2
    have h5 : (c : ℝ) ^ 8 / (16 : ℝ) ^ 8 ≤ (2 : ℝ) ^ c := h2.trans (h3.le.trans h4)
    have h6 := (div_le_iff₀ (by positivity : (0 : ℝ) < (16 : ℝ) ^ 8)).mp h5
    linarith
  have hsq4 : ((c : ℝ) ^ 4) ^ 2 ≤ (131072 * Real.sqrt (k : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hk_pos.le]
    have hc8 : ((c : ℝ) ^ 4) ^ 2 = (c : ℝ) ^ 8 := by ring
    rw [hc8]
    calc (c : ℝ) ^ 8 ≤ (16 : ℝ) ^ 8 * (2 : ℝ) ^ c := hpow8
      _ ≤ (16 : ℝ) ^ 8 * (4 * (k : ℝ)) := mul_le_mul_of_nonneg_left h2c_le (by positivity)
      _ = 131072 ^ 2 * (k : ℝ) := by ring
  have hc4_le : (c : ℝ) ^ 4 ≤ 131072 * Real.sqrt (k : ℝ) := by
    nlinarith [sq_nonneg ((c : ℝ) ^ 4 - 131072 * Real.sqrt (k : ℝ)),
      pow_nonneg (Nat.cast_nonneg (α := ℝ) c) 4, hsqrt_pos]
  calc (c : ℝ) ^ 4 / (k : ℝ) ≤ (131072 * Real.sqrt (k : ℝ)) / (k : ℝ) :=
        div_le_div_of_nonneg_right hc4_le hk_pos.le
    _ = 131072 / Real.sqrt (k : ℝ) := by
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        field_simp [hk_pos.ne', hsqrt_pos.ne']; linarith

private lemma sq_div_two_pow_le {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ m ≤ 864 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : (m : ℝ) / 6 ≤ Real.exp ((m : ℝ) / 6) := by linarith [Real.add_one_le_exp ((m : ℝ) / 6)]
  have h2 : ((m : ℝ) / 6) ^ 3 ≤ (Real.exp ((m : ℝ) / 6)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
  have h3 : (Real.exp ((m : ℝ) / 6)) ^ 3 = (Real.exp (1 / 2 : ℝ)) ^ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
  have h4 : (Real.exp (1 / 2 : ℝ)) ^ m ≤ (2 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le exp_half_le_two m
  rw [div_pow] at h2
  have h5 : (m : ℝ) ^ 3 ≤ 216 * (2 : ℝ) ^ m := by
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 6 ^ 3)).mp (h2.trans (h3.le.trans h4))
    linarith [show (6 : ℝ) ^ 3 = 216 by norm_num]
  rw [div_le_div_iff₀ (by positivity) hm_pos]
  push_cast
  nlinarith

private lemma a_loc_ge_of_l {l : ℕ} {A : ℝ} (hA : 0 ≤ A) (hl : Nat.ceil ((A + 1) ^ 8) ≤ l) :
    A ≤ ((a_loc l + 1 : ℕ) : ℝ) := by
  have h1 : (A + 1) ^ 8 ≤ (l + 3 : ℝ) := by
    have hc : (A + 1) ^ 8 ≤ (l : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hl)
    linarith
  have h2 : A + 1 ≤ (l + 3 : ℝ) ^ (1 / 8 : ℝ) := by
    have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast (A + 1) 8, ← Real.rpow_mul (by positivity)] at hpow
    simpa using hpow
  have hfl : (l + 3 : ℝ) ^ (1 / 8 : ℝ) - 1 ≤ (Nat.floor ((l + 3 : ℝ) ^ (1 / 8 : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one ((l + 3 : ℝ) ^ (1 / 8 : ℝ))]
  have haloc : (Nat.floor ((l + 3 : ℝ) ^ (1 / 8 : ℝ)) : ℝ) ≤ (a_loc l : ℝ) := by
    unfold a_loc; exact_mod_cast le_max_right 4 (Nat.floor ((l + 3 : ℝ) ^ (1 / 8 : ℝ)))
  push_cast; linarith

private lemma phi_fn_le_of_large {d : ℕ} (hd : 3 ≤ d) {t δ : ℝ} (hδ : 0 < δ)
    (ht : max (Real.exp (Real.exp 1)) (Real.exp ((2 * max 1 (1 / δ)) ^ 2)) ≤ t) :
    Φ_fn d t ≤ δ := by
  have htee : Real.exp (Real.exp 1) ≤ t := le_trans (le_max_left _ _) ht
  have htexp : Real.exp ((2 * max 1 (1 / δ)) ^ 2) ≤ t := le_trans (le_max_right _ _) ht
  have hZ1 := Z_fn_ge_half_sqrt_log htee
  have hlog : (2 * max 1 (1 / δ)) ^ 2 ≤ Real.log t := by
    rw [← Real.log_exp ((2 * max 1 (1 / δ)) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) htexp
  have hlog2 : Real.log t ≤ Real.log (Real.exp 1 + t) :=
    Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) htee) (by linarith [Real.exp_pos (1 : ℝ)])
  have hsqrt : 2 * max 1 (1 / δ) ≤ Real.sqrt (Real.log (Real.exp 1 + t)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * max 1 (1 / δ))]
    exact Real.sqrt_le_sqrt (hlog.trans hlog2)
  have hZge : max 1 (1 / δ) ≤ Z_fn t := by linarith
  have hZ1_ge : 1 ≤ Z_fn t := le_trans (le_max_left _ _) hZge
  have hZδ : 1 / δ ≤ Z_fn t := le_trans (le_max_right _ _) hZge
  unfold Φ_fn
  have hexp_le : (2 - (d : ℝ)) ≤ (-1 : ℝ) := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  calc (Z_fn t) ^ (2 - (d : ℝ)) ≤ (Z_fn t) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1_ge hexp_le
    _ = 1 / Z_fn t := by rw [Real.rpow_neg_one, one_div]
    _ ≤ δ := by
        rw [div_le_iff₀ (by linarith)]
        have := (div_le_iff₀ hδ).mp hZδ
        linarith

private lemma eta_sub_pLong_le {d l M_cut : ℕ} (hd : 3 ≤ d) {β : ℝ}
    (hβ : β₀_Q5 d ≤ β) (hL : L₀_Q5 d β ≤ l + 3)
    (hM_lo : a_loc l + 1 ≤ M_cut) (hM_hi : M_cut ≤ V d l)
    (hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (M_cut : ℝ)))
    (ha_sqrt : a_loc l ≤ Nat.floor (Real.sqrt (V d l : ℝ)))
    (hsqrt_M : Nat.floor (Real.sqrt (V d l : ℝ)) ≤ M_cut) :
    |eta_L d l β - pLong d l (a_loc l) β| ≤
      C_win d β * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ)) := by
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ
  have hβ_pos : 0 < β := by linarith
  have hle : eta_L d l β ≤ pLong d l (a_loc l) β := by
    unfold eta_L pLong
    refine avg_mono d l β hβ_pos.le _ _ fun σ => ?_
    by_cases h1 : Nat.floor (Real.sqrt (V d l : ℝ)) < len d l σ 0
    · have h2 : a_loc l < len d l σ 0 := lt_of_le_of_lt ha_sqrt h1
      simp only [h1, h2, ↓reduceIte, le_rfl]
    · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have hdiff : pLong d l (a_loc l) β - eta_L d l β =
      avg d l β (fun σ => (if a_loc l < len d l σ 0 then (1 : ℝ) else 0) -
        (if Nat.floor (Real.sqrt (V d l : ℝ)) < len d l σ 0 then (1 : ℝ) else 0)) := by
    unfold eta_L pLong
    have hsub : (fun σ => (if a_loc l < len d l σ 0 then (1 : ℝ) else 0) -
        (if Nat.floor (Real.sqrt (V d l : ℝ)) < len d l σ 0 then (1 : ℝ) else 0)) =
      fun σ => (if a_loc l < len d l σ 0 then (1 : ℝ) else 0) +
        (-1 : ℝ) * (if Nat.floor (Real.sqrt (V d l : ℝ)) < len d l σ 0 then (1 : ℝ) else 0) := by
      funext σ; ring
    rw [hsub, avg_add, avg_mul_const]; ring
  rw [hdiff]
  have hmo : avg d l β (fun σ => (if a_loc l < len d l σ 0 then (1 : ℝ) else 0) -
        (if Nat.floor (Real.sqrt (V d l : ℝ)) < len d l σ 0 then (1 : ℝ) else 0)) ≤
      avg d l β (fun σ => if a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut then (1 : ℝ) else 0) := by
    refine avg_mono d l β hβ_pos.le _ _ fun σ => ?_
    by_cases h1 : a_loc l < len d l σ 0
    · by_cases h2 : Nat.floor (Real.sqrt (V d l : ℝ)) < len d l σ 0
      · simp only [h1, h2, ↓reduceIte, sub_self]; split_ifs <;> norm_num
      · have hwin : a_loc l + 1 ≤ len d l σ 0 ∧ len d l σ 0 ≤ M_cut := ⟨by omega, by omega⟩
        rw [ite_eq_left_iff.mpr fun hc => absurd h1 hc, ite_eq_right_iff.mpr fun hc => absurd hc h2,
          ite_eq_left_iff.mpr fun hc => absurd hwin hc]; norm_num
    · have h2 : ¬ Nat.floor (Real.sqrt (V d l : ℝ)) < len d l σ 0 := fun hc => h1 (lt_of_le_of_lt ha_sqrt hc)
      simp only [h1, h2, ↓reduceIte, sub_self]; split_ifs <;> norm_num
  have ha4 : 4 ≤ a_loc l + 1 := by have := a_loc_ge_4 l; omega
  exact hmo.trans (prob_cycle_window_le hd hβ hL ha4 hM_lo hM_hi hq2_lo 0)

private lemma m_cut_props {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo : ℝ}
    (hSpec : WindowParamsSpec d l hd β M C_p c_lam_lo) :
    let k := k_param d l
    let M_cut := Nat.floor ((V d l : ℝ) / Real.sqrt (Real.sqrt (k : ℝ)))
    1 ≤ M_cut ∧ a_loc l + 1 ≤ M_cut ∧ M_cut ≤ V d l ∧
    a_loc l ≤ Nat.floor (Real.sqrt (V d l : ℝ)) ∧
    Nat.floor (Real.sqrt (V d l : ℝ)) ≤ M_cut ∧
    (M_cut : ℝ) / (V d l : ℝ) ≤ 1 / Real.sqrt (Real.sqrt (k : ℝ)) ∧
    (V d l : ℝ) / (M_cut : ℝ) ≤ 2 * Real.sqrt (Real.sqrt (k : ℝ)) := by
  intro k M_cut
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hk16 : 16 ≤ k := hSpec.hk_ge16
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsk_ge4 : 4 ≤ Real.sqrt (k : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk16)
  have hq_pos : 0 < Real.sqrt (Real.sqrt (k : ℝ)) := Real.sqrt_pos.mpr hsk_pos
  have hq_ge2 : 2 ≤ Real.sqrt (Real.sqrt (k : ℝ)) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hsk_ge4
  have hq_le_sk : Real.sqrt (Real.sqrt (k : ℝ)) ≤ Real.sqrt (k : ℝ) := by
    have : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith [Real.mul_self_sqrt hk_pos.le]
    exact Real.sqrt_le_sqrt this
  have hsk_le_k : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith [Real.mul_self_sqrt hk_pos.le]
  have hcut := hSpec.hcut_ovl
  have hkaV : (k : ℝ) ^ 2 * ((a_loc l + 1 : ℕ) : ℝ) ≤ (V d l : ℝ) := by
    have h1 := (div_le_div_iff₀ hV_pos hk_pos).mp hcut
    nlinarith
  have ha4 : (5 : ℝ) ≤ ((a_loc l + 1 : ℕ) : ℝ) := by
    have := a_loc_ge_4 l; exact_mod_cast (by omega : 5 ≤ a_loc l + 1)
  have hk2_le_V : (k : ℝ) ^ 2 ≤ (V d l : ℝ) := by nlinarith
  have hratio_ge4 : 4 ≤ (V d l : ℝ) / Real.sqrt (Real.sqrt (k : ℝ)) := by
    rw [le_div_iff₀ hq_pos]
    have hk16R : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
    nlinarith
  have hM_ge_half : (1 / 2 : ℝ) * ((V d l : ℝ) / Real.sqrt (Real.sqrt (k : ℝ))) ≤ (M_cut : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((V d l : ℝ) / Real.sqrt (Real.sqrt (k : ℝ)))
    dsimp only [M_cut]; linarith
  have hM_le_rat : (M_cut : ℝ) ≤ (V d l : ℝ) / Real.sqrt (Real.sqrt (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have hM1 : 1 ≤ M_cut := by
    have : (2 : ℝ) ≤ (M_cut : ℝ) := by linarith
    have : (1 : ℝ) ≤ (M_cut : ℝ) := by linarith
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < (M_cut : ℝ) := Nat.cast_pos.mpr hM1
  have haM : a_loc l + 1 ≤ M_cut := by
    have ha_le : ((a_loc l + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * ((V d l : ℝ) / Real.sqrt (Real.sqrt (k : ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ hq_pos]
      have hk16R : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
      have h2q : 2 * Real.sqrt (Real.sqrt (k : ℝ)) ≤ (k : ℝ) ^ 2 := by nlinarith
      nlinarith
    have : ((a_loc l + 1 : ℕ) : ℝ) ≤ (M_cut : ℝ) := ha_le.trans hM_ge_half
    exact_mod_cast this
  have hMV : M_cut ≤ V d l := by
    have hle : (V d l : ℝ) / Real.sqrt (Real.sqrt (k : ℝ)) ≤ (V d l : ℝ) :=
      div_le_self hV_pos.le (by linarith)
    exact_mod_cast hM_le_rat.trans hle
  have ha_sqrt : a_loc l ≤ Nat.floor (Real.sqrt (V d l : ℝ)) := by
    have h1 : ((a_loc l + 1 : ℕ) : ℝ) ≤ Real.sqrt (V d l : ℝ) := by
      have hsq : ((a_loc l + 1 : ℕ) : ℝ) ^ 2 ≤ (V d l : ℝ) := by
        have hka : ((a_loc l + 1 : ℕ) : ℝ) ≤ (V d l : ℝ) / (k : ℝ) ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hk_pos)).mpr (by linarith)
        have hV_ge_a : ((a_loc l + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 ∨ (k : ℝ) ^ 2 ≤ ((a_loc l + 1 : ℕ) : ℝ) := le_total _ _
        have hball := hSpec.hball_ovl
        have hfit := hSpec.hfit
        have hR_ge : a_loc l + 1 ≤ R_ball_param l := by
          have hK1 : 1 ≤ K_hop_param l := le_max_left _ _
          nlinarith
        have ha_le_4R : ((a_loc l + 1 : ℕ) : ℝ) ^ 2 ≤ ((4 * R_ball_param l + 1 : ℕ) : ℝ) ^ d := by
          have hbase : (a_loc l + 1 : ℕ) ≤ 4 * R_ball_param l + 1 := by omega
          have hbaseR : ((a_loc l + 1 : ℕ) : ℝ) ≤ ((4 * R_ball_param l + 1 : ℕ) : ℝ) := by exact_mod_cast hbase
          have h1R : (1 : ℝ) ≤ ((4 * R_ball_param l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * R_ball_param l + 1)
          calc ((a_loc l + 1 : ℕ) : ℝ) ^ 2 ≤ ((4 * R_ball_param l + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hbaseR 2
            _ ≤ ((4 * R_ball_param l + 1 : ℕ) : ℝ) ^ d := pow_le_pow_right₀ h1R (by omega)
        have h4R_le : ((4 * R_ball_param l + 1 : ℕ) : ℝ) ^ d ≤ (V d l : ℝ) := by
          have h1' := (div_le_div_iff₀ hV_pos hk_pos).mp hball
          nlinarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast (by omega : 1 ≤ k)]
        exact ha_le_4R.trans h4R_le
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((a_loc l + 1 : ℕ) : ℝ))]
      exact Real.sqrt_le_sqrt hsq
    have hfl := Nat.lt_floor_add_one (Real.sqrt (V d l : ℝ))
    have : (a_loc l : ℝ) ≤ (Nat.floor (Real.sqrt (V d l : ℝ)) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one] at h1; linarith
    exact_mod_cast this
  have hsqrt_M : Nat.floor (Real.sqrt (V d l : ℝ)) ≤ M_cut := by
    have h1 : Real.sqrt (V d l : ℝ) ≤ (V d l : ℝ) / Real.sqrt (Real.sqrt (k : ℝ)) := by
      rw [le_div_iff₀ hq_pos]
      have hsqV : Real.sqrt (V d l : ℝ) * Real.sqrt (V d l : ℝ) = (V d l : ℝ) := Real.mul_self_sqrt hV_pos.le
      have hqV : Real.sqrt (Real.sqrt (k : ℝ)) ≤ Real.sqrt (V d l : ℝ) := by
        have hk_le_V : (k : ℝ) ≤ (V d l : ℝ) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          nlinarith
        exact hq_le_sk.trans (Real.sqrt_le_sqrt hk_le_V)
      nlinarith [Real.sqrt_nonneg (V d l : ℝ)]
    exact Nat.floor_mono h1
  have hMV_div : (M_cut : ℝ) / (V d l : ℝ) ≤ 1 / Real.sqrt (Real.sqrt (k : ℝ)) := by
    rw [div_le_div_iff₀ hV_pos hq_pos]
    have := (le_div_iff₀ hq_pos).mp hM_le_rat
    linarith
  have hVM_div : (V d l : ℝ) / (M_cut : ℝ) ≤ 2 * Real.sqrt (Real.sqrt (k : ℝ)) := by
    rw [div_le_iff₀ hM_pos]
    have h1 := mul_le_mul_of_nonneg_left hM_ge_half (by positivity : 0 ≤ 2 * Real.sqrt (Real.sqrt (k : ℝ)))
    have h2 : 2 * Real.sqrt (Real.sqrt (k : ℝ)) * (1 / 2 * ((V d l : ℝ) / Real.sqrt (Real.sqrt (k : ℝ)))) = (V d l : ℝ) := by
      field_simp [hq_pos.ne']
    linarith
  exact ⟨hM1, haM, hMV, ha_sqrt, hsqrt_M, hMV_div, hVM_div⟩

private lemma combined_dev_bound_lt_eps {d l K_cap : ℕ} (hd : 3 ≤ d) (hK2 : 2 ≤ K_cap)
    {β M_β C_p c_lam_lo C_r η0 lam0 rho0 mix0 ε δ : ℝ}
    (hβ_Q5 : β₀_Q5 d ≤ β) (hCp_pos : 0 < C_p) (hCr_pos : 0 < C_r) (hε : 0 < ε)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1 / 2)
    (hK_tail : 2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 *
      (Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ (K_cap / 2)) < ε / 2)
    (h2Bδ : 2 * ((2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 + 2 * (10 ^ 10 : ℝ) + 32000) *
      (131072 * (C_p + 1) + 100 * C_p + 100 * (2 : ℝ) ^ d +
        100 * (16 * (d : ℝ) + 7) * max 1 (C_win d β) + 100 * C_r ^ 2 + 200)) * δ ≤ ε / 2)
    (hSpec : WindowParamsSpec d l hd β M_β C_p c_lam_lo)
    (hQ25_u : ∀ (F : Equiv.Perm (TorusModel.X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
        |(1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
            BoxReconnectQ25.boxInjAvg d l (r_param d l) (k_param d l) (fun t =>
              (1 / ((k_param d l).factorial : ℝ)) *
                ∑ τ : Equiv.Perm (Fin (k_param d l)),
                  TorusModel.avg d l (u_q_param d l) (fun σ =>
                    F (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                      (BoxReconnectQ25.shiftedCut_injective t z) τ))) -
          TorusModel.avg d l (u_q_param d l) F| ≤ 3 / Real.sqrt (k_param d l : ℝ))
    (hl_L : L₀_Q5 d β ≤ l + 3)
    (hZpow_δ : (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ≤ δ)
    (hZpow_sq : C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ≤ δ ^ 2 / (max 1 (4 * |B_boot d β| * (k_boot d β : ℝ) + 1)) ^ 2)
    (hinv_V_δ : 1 / (V d l : ℝ) ≤ δ)
    (hPhi_δ : Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) ≤ δ)
    (hexp_δ : Real.exp (-((a_loc l + 1 : ℕ) : ℝ)) ≤ δ)
    (heta_r : |eta_L d l β - η0| ≤ C_r * (Z_fn (V d l : ℝ)) ^ (-chi_exp d))
    (hlam_r : |lambda_L d l (by omega) β - lam0| ≤ C_r * (Z_fn (V d l : ℝ)) ^ (-chi_exp d))
    (hrho_r : |rho_L d l (by omega) β - rho0| ≤ C_r * (Z_fn (V d l : ℝ)) ^ (-chi_exp d))
    (hmix_r : |twoMix_L d l (by omega) β - 2 * mix0| ≤ C_r * (Z_fn (V d l : ℝ)) ^ (-chi_exp d))
    (hη_lo : (1 / 8 : ℝ) ≤ η0) (hη_hi : η0 ≤ 1)
    (hlam_bd : |lam0| ≤ 1) (hrho_bd : |rho0| ≤ 1) (hmix_bd : |mix0| ≤ 1) :
    2 * TorusModel.avg d l β (fun σ => (arcDevC d l η0 lam0 rho0 σ) ^ 2) +
    2 * seqAvg d l β (fun n f => (arcDevH d l β η0 lam0 mix0 n f) ^ 2) < ε := by
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ_Q5
  have hβ_pos : 0 < β := by linarith only [hβ16]
  let B_q2 : ℝ := max 1 (4 * |B_boot d β| * (k_boot d β : ℝ) + 1)
  let C_win_pos : ℝ := max 1 (C_win d β)
  let M_scale : ℝ := 2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 + 2 * (10 ^ 10 : ℝ) + 32000
  let B_rem : ℝ := M_scale * (131072 * (C_p + 1) + 100 * C_p + 100 * (2 : ℝ) ^ d + 100 * (16 * (d : ℝ) + 7) * C_win_pos + 100 * C_r ^ 2 + 200)
  set k := k_param d l
  have hk16 : 16 ≤ k := hSpec.hk_ge16
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hq_pos : 0 < Real.sqrt (Real.sqrt (k : ℝ)) := Real.sqrt_pos.mpr hsk_pos
  have hB_ge1 : 1 ≤ B_q2 := le_max_left _ _
  have hinv_sk : 1 / Real.sqrt (k : ℝ) ≤ δ ^ 2 / B_q2 ^ 2 := hSpec.hinv_sqrt_k.trans hZpow_sq
  have hinv_sk_δ : 1 / Real.sqrt (k : ℝ) ≤ δ := by
    have h1 : δ ^ 2 / B_q2 ^ 2 ≤ δ ^ 2 := div_le_self (sq_nonneg δ) (by nlinarith only [hB_ge1])
    nlinarith only [hinv_sk, h1, hδ_le1, hδ_pos]
  have hinv_qk : 1 / Real.sqrt (Real.sqrt (k : ℝ)) ≤ δ / B_q2 := by
    have h1 := Real.sqrt_le_sqrt hinv_sk
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_div (sq_nonneg δ),
      Real.sqrt_sq hδ_pos.le, Real.sqrt_sq (by linarith only [hB_ge1] : 0 ≤ B_q2)] at h1
    exact h1
  have hinv_qk_δ : 1 / Real.sqrt (Real.sqrt (k : ℝ)) ≤ δ :=
    hinv_qk.trans (div_le_self hδ_pos.le hB_ge1)
  have hinv_k_δ : 1 / (k : ℝ) ≤ δ := by
    have hle : 1 / (k : ℝ) ≤ 1 / Real.sqrt (k : ℝ) := by
      refine div_le_div_of_nonneg_left zero_le_one hsk_pos ?_
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith only [hk1, hsk_pos, Real.mul_self_sqrt hk_pos.le]
    exact hle.trans hinv_sk_δ
  set M_cut := Nat.floor ((V d l : ℝ) / Real.sqrt (Real.sqrt (k : ℝ)))
  obtain ⟨hM1, hM_lo, hM_hi, ha_sqrt, hsqrt_M, hMV_div, hVM_div⟩ := m_cut_props hd hSpec
  have hq2_lo : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (M_cut : ℝ)) := by
    have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have hM_pos : (0 : ℝ) < (M_cut : ℝ) := Nat.cast_pos.mpr hM1
    rw [div_le_div_iff₀ hV_pos (by positivity)]
    have hBb : B_boot d β * (k_boot d β : ℝ) * 4 ≤ B_q2 := by
      have h1 : B_boot d β ≤ |B_boot d β| := le_abs_self _
      have h2 : 4 * |B_boot d β| * (k_boot d β : ℝ) + 1 ≤ B_q2 := le_max_right _ _
      have hk_nn : (0 : ℝ) ≤ (k_boot d β : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, h2, hk_nn]
    have hMV_B : (M_cut : ℝ) / (V d l : ℝ) ≤ 1 / B_q2 :=
      hMV_div.trans (hinv_qk.trans (div_le_div_of_nonneg_right (by linarith only [hδ_le1]) (by linarith only [hB_ge1])))
    have hMV_B' : B_q2 * (M_cut : ℝ) ≤ (V d l : ℝ) := by
      have htmp := (div_le_div_iff₀ hV_pos (by linarith only [hB_ge1] : 0 < B_q2)).mp hMV_B
      linarith only [htmp]
    nlinarith only [hBb, hMV_B', hM_pos]
  have hdevC := avg_arcDevC_sq_le hd hβ_pos.le hη_lo hη_hi hlam_bd hrho_bd hSpec
  have hdevH := seqAvg_arcDevH_sq_le (K_cap := K_cap) hd hK2 (by linarith only [hβ16]) hη_lo hη_hi hlam_bd hmix_bd hSpec hQ25_u
  have hWC_diff := avg_W_diff_cut_C_sq_le (lam := lam0) hd hβ_pos.le hSpec
  have hWC_same := avg_W_same_cut_C_sq_le (rho := rho0) hd hβ_pos.le hSpec
  have ha4 : 4 ≤ a_loc l + 1 := by have := a_loc_ge_4 l; omega
  have hWH_diff := seqAvg_W_diff_cut_H_sq_le (M_cut := M_cut) (lam := lam0) hd hβ_Q5 hl_L ha4 hM_lo hM_hi hq2_lo hSpec
  have hWH_same := seqAvg_W_same_cut_H_sq_le (M_cut := M_cut) (mix := mix0) hd hβ_Q5 hl_L ha4 hM_lo hM_hi hq2_lo hSpec
  have heta_pL := eta_sub_pLong_le hd hβ_Q5 hl_L hM_lo hM_hi hq2_lo ha_sqrt hsqrt_M
  have hclog := clog_pow4_div_le hk16
  have hclog_δ : ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((C_p + 1) / (k : ℝ)) ≤ 131072 * (C_p + 1) * δ := by
    have heq : ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((C_p + 1) / (k : ℝ)) = (C_p + 1) * (((Nat.clog 2 (k + 1) : ℝ) ^ 4) / (k : ℝ)) := by ring
    rw [heq]
    calc (C_p + 1) * (((Nat.clog 2 (k + 1) : ℝ) ^ 4) / (k : ℝ))
        ≤ (C_p + 1) * (131072 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hclog (by positivity)
      _ = 131072 * (C_p + 1) * (1 / Real.sqrt (k : ℝ)) := by ring
      _ ≤ 131072 * (C_p + 1) * δ := mul_le_mul_of_nonneg_left hinv_sk_δ (by positivity)
  have hrate_sq : ∀ x : ℝ, |x| ≤ C_r * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) → x ^ 2 ≤ C_r ^ 2 * δ := fun x hx => by
    have h1 : |x| ≤ C_r * δ := hx.trans (mul_le_mul_of_nonneg_left hZpow_δ hCr_pos.le)
    rw [← sq_abs]
    calc |x| ^ 2 ≤ (C_r * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = C_r ^ 2 * δ ^ 2 := by ring
      _ ≤ C_r ^ 2 * δ := mul_le_mul_of_nonneg_left (by nlinarith only [hδ_le1, hδ_pos]) (sq_nonneg C_r)
  have hη_sq : (eta_L d l β - η0) ^ 2 ≤ C_r ^ 2 * δ := hrate_sq _ heta_r
  have hlam_sq : (lambda_L d l (by omega) β - lam0) ^ 2 ≤ C_r ^ 2 * δ := hrate_sq _ hlam_r
  have hrho_sq : (rho_L d l (by omega) β - rho0) ^ 2 ≤ C_r ^ 2 * δ := hrate_sq _ hrho_r
  have hmix_sq : (twoMix_L d l (by omega) β - 2 * mix0) ^ 2 ≤ C_r ^ 2 * δ := hrate_sq _ hmix_r
  have hCwin_le : C_win d β ≤ C_win_pos := le_max_right _ _
  have hbad_win : C_win d β * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ)) ≤ 2 * C_win_pos * δ := by
    have hsum : Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ) ≤ 2 * δ := by
      have hmv := hMV_div.trans hinv_qk_δ
      linarith only [hPhi_δ, hmv]
    have hnn : 0 ≤ Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ) := by
      exact add_nonneg (by unfold Φ_fn; exact Real.rpow_nonneg (Z_fn_pos (by positivity)).le _) (by positivity)
    calc C_win d β * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ))
        ≤ C_win_pos * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ)) :=
          mul_le_mul_of_nonneg_right hCwin_le hnn
      _ ≤ C_win_pos * (2 * δ) := mul_le_mul_of_nonneg_left hsum (by dsimp only [C_win_pos]; positivity)
      _ = 2 * C_win_pos * δ := by ring
  have hGcut_δ : ((V d l : ℝ) / (M_cut : ℝ)) * (2 * C_p / Real.sqrt (k : ℝ)) ≤ 4 * C_p * δ := by
    have hsq_eq : Real.sqrt (Real.sqrt (k : ℝ)) * Real.sqrt (Real.sqrt (k : ℝ)) = Real.sqrt (k : ℝ) :=
      Real.mul_self_sqrt hsk_pos.le
    calc ((V d l : ℝ) / (M_cut : ℝ)) * (2 * C_p / Real.sqrt (k : ℝ))
        ≤ (2 * Real.sqrt (Real.sqrt (k : ℝ))) * (2 * C_p / Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hVM_div (by positivity)
      _ = 4 * C_p * (1 / Real.sqrt (Real.sqrt (k : ℝ))) := by
          field_simp [hsk_pos.ne', hq_pos.ne']; linarith only [hsq_eq]
      _ ≤ 4 * C_p * δ := mul_le_mul_of_nonneg_left hinv_qk_δ (by positivity)
  have hCp_sk : C_p / Real.sqrt (k : ℝ) ≤ C_p * δ := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_sk_δ hCp_pos.le
  have h2d_k : (2 : ℝ) ^ d / (k : ℝ) ≤ (2 : ℝ) ^ d * δ := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_k_δ (by positivity)
  have h2d_sk : (2 : ℝ) ^ d / Real.sqrt (k : ℝ) ≤ (2 : ℝ) ^ d * δ := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_sk_δ (by positivity)
  have hWC_diff_δ :
      (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        boxInjAvg d l (r_param d l) k (fun t =>
          TorusModel.avg d l β (fun σ =>
            (W_diff_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - lam0) ^ 2)) ≤
      (3 * C_p + 9 * (2 : ℝ) ^ d + 3 * C_r ^ 2 + 24) * δ := by
    have hdiv : (6 + 3 * (2 : ℝ) ^ d) / (k : ℝ) = 6 * (1 / (k : ℝ)) + 3 * ((2 : ℝ) ^ d / (k : ℝ)) := by ring
    have h2k : 2 / (k : ℝ) = 2 * (1 / (k : ℝ)) := by ring
    exact hWC_diff.trans (by linarith only [hdiv, h2k, hinv_k_δ, h2d_k, hCp_sk, hlam_sq])
  have hWC_same_δ :
      (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        boxInjAvg d l (r_param d l) k (fun t =>
          TorusModel.avg d l β (fun σ =>
            (W_same_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - rho0) ^ 2)) ≤
      (6 * C_p + 15 * (2 : ℝ) ^ d + 6 * C_win_pos + 3 * C_r ^ 2 + 45) * δ := by
    have hdiv1 : (7 + 3 * (2 : ℝ) ^ d) / (2 * Real.sqrt (k : ℝ)) =
        (7 / 2) * (1 / Real.sqrt (k : ℝ)) + (3 / 2) * ((2 : ℝ) ^ d / Real.sqrt (k : ℝ)) := by ring
    have hdiv2 : (6 + 3 * (2 : ℝ) ^ d) / (k : ℝ) = 6 * (1 / (k : ℝ)) + 3 * ((2 : ℝ) ^ d / (k : ℝ)) := by ring
    have h4k : 4 / (k : ℝ) = 4 * (1 / (k : ℝ)) := by ring
    have h2d_δ_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d * δ := mul_nonneg (by positivity) hδ_pos.le
    have heta_bad := heta_pL.trans hbad_win
    exact hWC_same.trans (by linarith only [hdiv1, hdiv2, h4k, hinv_sk_δ, h2d_sk, hinv_k_δ, h2d_k, hCp_sk, hrho_sq, heta_bad, h2d_δ_nn, hδ_pos])
  have hWH_common :
      3 * (2 * ((16 * (d : ℝ) + 6) * C_win d β * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ)) +
            8 * Real.exp (-((a_loc l + 1 : ℕ) : ℝ))) +
          8 / (k : ℝ) + 4 * ((V d l : ℝ) / (M_cut : ℝ)) * (2 * C_p / Real.sqrt (k : ℝ)) + 4 / (V d l : ℝ)) +
      3 * ((9 + 12 * (2 : ℝ) ^ d) / (k : ℝ) + 12 / (V d l : ℝ)) ≤
      (48 * C_p + 36 * (2 : ℝ) ^ d + 12 * (16 * (d : ℝ) + 6) * C_win_pos + 147) * δ := by
    have h1 : (16 * (d : ℝ) + 6) * C_win d β * (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (M_cut : ℝ) / (V d l : ℝ)) ≤
        (16 * (d : ℝ) + 6) * (2 * C_win_pos * δ) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbad_win (by positivity)
    have hdiv : (9 + 12 * (2 : ℝ) ^ d) / (k : ℝ) = 9 * (1 / (k : ℝ)) + 12 * ((2 : ℝ) ^ d / (k : ℝ)) := by ring
    have h8k : 8 / (k : ℝ) = 8 * (1 / (k : ℝ)) := by ring
    have h4V : 4 / (V d l : ℝ) = 4 * (1 / (V d l : ℝ)) := by ring
    have h12V : 12 / (V d l : ℝ) = 12 * (1 / (V d l : ℝ)) := by ring
    linarith only [h1, hdiv, h8k, h4V, h12V, hexp_δ, hinv_k_δ, hGcut_δ, hinv_V_δ, h2d_k]
  have hWH_diff_δ :
      (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        boxInjAvg d l (r_param d l) k (fun t =>
          seqAvg d l β (fun n f =>
            (W_diff_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) (W_H_push d l β n f) - lam0) ^ 2)) ≤
      (48 * C_p + 36 * (2 : ℝ) ^ d + 12 * (16 * (d : ℝ) + 6) * C_win_pos + 3 * C_r ^ 2 + 147) * δ :=
    hWH_diff.trans (by linarith only [hWH_common, hlam_sq])
  have hWH_same_δ :
      (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        boxInjAvg d l (r_param d l) k (fun t =>
          seqAvg d l β (fun n f =>
            (W_same_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) (W_H_push d l β n f) - 2 * mix0) ^ 2)) ≤
      (48 * C_p + 36 * (2 : ℝ) ^ d + 12 * (16 * (d : ℝ) + 6) * C_win_pos + 3 * C_r ^ 2 + 147) * δ :=
    hWH_same.trans (by linarith only [hWH_common, hmix_sq])
  have hC_tot : 2 * TorusModel.avg d l β (fun σ => (arcDevC d l η0 lam0 rho0 σ) ^ 2) ≤
      (32000 + 2 * (10 ^ 10 : ℝ) * (131072 * (C_p + 1) + 12 * C_p + 24 * (2 : ℝ) ^ d + 6 * C_win_pos + 8 * C_r ^ 2 + 69)) * δ := by
    have h1 : 16000 / Real.sqrt (k : ℝ) ≤ 16000 * δ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_sk_δ (by norm_num)
    have h2 : 3 * C_p / Real.sqrt (k : ℝ) ≤ 3 * C_p * δ := by
      rw [mul_div_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hCp_sk (by norm_num)
    have hinner : ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((C_p + 1) / (k : ℝ)) + 3 * C_p / Real.sqrt (k : ℝ) +
        2 * (eta_L d l β - η0) ^ 2 +
        (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          boxInjAvg d l (r_param d l) k (fun t =>
            TorusModel.avg d l β (fun σ =>
              (W_same_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - rho0) ^ 2)) +
        (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          boxInjAvg d l (r_param d l) k (fun t =>
            TorusModel.avg d l β (fun σ =>
              (W_diff_cut σ (shiftedCut t z) (shiftedCut_injective t z) (W_C d l) - lam0) ^ 2)) ≤
        (131072 * (C_p + 1) + 12 * C_p + 24 * (2 : ℝ) ^ d + 6 * C_win_pos + 8 * C_r ^ 2 + 69) * δ := by
      linarith only [hclog_δ, h2, hη_sq, hWC_same_δ, hWC_diff_δ]
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (10 ^ 10 : ℝ))
    have hstep := hdevC.trans (add_le_add h1 hmul)
    linarith only [hstep]
  have hH_tot : 2 * seqAvg d l β (fun n f => (arcDevH d l β η0 lam0 mix0 n f) ^ 2) ≤
      2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 * (Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ (K_cap / 2)) +
      2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 *
        (131072 * (C_p + 1) + 97 * C_p + 72 * (2 : ℝ) ^ d + 24 * (16 * (d : ℝ) + 6) * C_win_pos + 7 * C_r ^ 2 + 295) * δ := by
    have h1 : (C_p + 1) / Real.sqrt (k : ℝ) ≤ (C_p + 1) * δ := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_sk_δ (by positivity)
    have hinner : ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((C_p + 1) / (k : ℝ)) + (C_p + 1) / Real.sqrt (k : ℝ) +
        (eta_L d l β - η0) ^ 2 +
        (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          boxInjAvg d l (r_param d l) k (fun t =>
            seqAvg d l β (fun n f =>
              (W_same_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) (W_H_push d l β n f) - 2 * mix0) ^ 2)) +
        (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          boxInjAvg d l (r_param d l) k (fun t =>
            seqAvg d l β (fun n f =>
              (W_diff_cut (endpL d l n f) (shiftedCut t z) (shiftedCut_injective t z) (W_H_push d l β n f) - lam0) ^ 2)) ≤
        (131072 * (C_p + 1) + 97 * C_p + 72 * (2 : ℝ) ^ d + 24 * (16 * (d : ℝ) + 6) * C_win_pos + 7 * C_r ^ 2 + 295) * δ := by
      linarith only [hclog_δ, h1, hη_sq, hWH_same_δ, hWH_diff_δ]
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hinner (Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ (K_cap / 2)))
      (by positivity : (0 : ℝ) ≤ 2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2)
    have h2H := mul_le_mul_of_nonneg_left hdevH (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [h2H, hmul]
  have hrem_le : (32000 + 2 * (10 ^ 10 : ℝ) * (131072 * (C_p + 1) + 12 * C_p + 24 * (2 : ℝ) ^ d + 6 * C_win_pos + 8 * C_r ^ 2 + 69)) * δ +
      2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 *
        (131072 * (C_p + 1) + 97 * C_p + 72 * (2 : ℝ) ^ d + 24 * (16 * (d : ℝ) + 6) * C_win_pos + 7 * C_r ^ 2 + 295) * δ ≤
      2 * B_rem * δ := by
    have hC_win_ge1 : 1 ≤ C_win_pos := le_max_left _ _
    have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hB1 : 131072 * (C_p + 1) + 12 * C_p + 24 * (2 : ℝ) ^ d + 6 * C_win_pos + 8 * C_r ^ 2 + 69 ≤
        131072 * (C_p + 1) + 100 * C_p + 100 * (2 : ℝ) ^ d + 100 * (16 * (d : ℝ) + 7) * C_win_pos + 100 * C_r ^ 2 + 200 := by
      nlinarith only [hCp_pos, hC_win_ge1, h2d_ge1, hd_ge3, sq_nonneg C_r]
    have hB2 : 131072 * (C_p + 1) + 97 * C_p + 72 * (2 : ℝ) ^ d + 24 * (16 * (d : ℝ) + 6) * C_win_pos + 7 * C_r ^ 2 + 295 ≤
        131072 * (C_p + 1) + 100 * C_p + 100 * (2 : ℝ) ^ d + 100 * (16 * (d : ℝ) + 7) * C_win_pos + 100 * C_r ^ 2 + 200 := by
      nlinarith only [hCp_pos, hC_win_ge1, h2d_ge1, hd_ge3, sq_nonneg C_r]
    have hB0 : 1 ≤ 131072 * (C_p + 1) + 100 * C_p + 100 * (2 : ℝ) ^ d + 100 * (16 * (d : ℝ) + 7) * C_win_pos + 100 * C_r ^ 2 + 200 := by
      nlinarith only [hCp_pos, hC_win_ge1, h2d_ge1, hd_ge3, sq_nonneg C_r]
    have hM1 : 32000 + 2 * (10 ^ 10 : ℝ) * (131072 * (C_p + 1) + 12 * C_p + 24 * (2 : ℝ) ^ d + 6 * C_win_pos + 8 * C_r ^ 2 + 69) ≤ B_rem := by
      dsimp only [B_rem, M_scale]
      have hK_nn : (0 : ℝ) ≤ 2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 := by positivity
      nlinarith only [hB1, hB0, hK_nn]
    have hM2 : 2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 *
        (131072 * (C_p + 1) + 97 * C_p + 72 * (2 : ℝ) ^ d + 24 * (16 * (d : ℝ) + 6) * C_win_pos + 7 * C_r ^ 2 + 295) ≤ B_rem := by
      dsimp only [B_rem, M_scale]
      have hK_nn : (0 : ℝ) ≤ 2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 := by positivity
      nlinarith only [hB2, hB0, hK_nn]
    nlinarith only [hM1, hM2, hδ_pos]
  linarith only [hC_tot, hH_tot, hrem_le, hK_tail, h2Bδ]

theorem Conjectures.EdgePublic.TothBridgeContactMeasures : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

∀ i : Fin d,
let y : X := fun j => if j = i then 1 else 0
let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
let rho := (μ {ω | one ω ∨ two ω}).toReal
let mix := (μ {ω | free ω 0 ∧ ¬ free ω y}).toReal
let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0

∀ (W0 : Type) [MeasurableSpace W0] (ρ : MeasureTheory.Measure W0) [MeasureTheory.IsProbabilityMeasure ρ]
 (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E l) (t : ℕ → W0 → ℕ → ℝ),
let num := fun l w (u : E l) (A : Set ℝ) =>
 ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
(∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ β ∧
 (∀ j, j < k → t l w j < t l w k)) →
(∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) →
(∀ l n (u : Fin n → E l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
 (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
 (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
 (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
 ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
       Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)) →
let run := fun l w n =>
 ((List.range n).map (fun j => step l (e l w j))).reverse.prod
let endp := fun l w => run l w (N l w)

let arc := fun (l : ℕ) w (x : X l) (n : ℕ) =>
 (Finset.range n).image (fun k => Nat.iterate (endp l w : X l → X l) k x)
let test := fun l w (A B : Finset (X l)) (j : ℕ) (u : E l) =>
 let R := (run l w j)⁻¹
 if R u.1 ∈ A ∧ R (step l u u.1) ∈ B then (1:ℝ) else 0
let dev := fun l w (A B : Finset (X l)) =>
 let D := β*d*V l
 let Δ := fun j : ℕ => (if j = N l w then β else t l w j) - (if j = 0 then 0 else t l w (j-1))
 let C := (∑ j ∈ Finset.range (N l w+1), Δ j * ∑ u, test l w A B j u)/D
 let H := (∑ j ∈ Finset.range (N l w), test l w A B j (e l w j))/D
 let base := lam/η^2*A.card*B.card/(V l:ℝ)^2
 let diag := ((A ∩ B).card:ℝ)/V l/η
 |C-base-rho*diag|+|H-base-2*mix*diag|
Filter.Tendsto (fun l => ∫ w, (sSup {v : ℝ | ∃ x y : X l, ∃ n k : ℕ,
 n ≤ len l (endp l w) x ∧ k ≤ len l (endp l w) y ∧
 v = dev l w (arc l w x n) (arc l w y k)})^2 ∂ρ) Filter.atTop (nhds 0))) := by
  classical
  intro d hd
  obtain ⟨b_wp, hb_wp, hwp⟩ := exists_window_params_spec hd
  have hb_gt1 : 1 < b_wp := by
    have h16 := sixteen_le_β₀_Q5 d
    linarith
  refine ⟨b_wp, hb_gt1, ?_⟩
  intro β hβ_b
  have hβ_Q5 : β₀_Q5 d ≤ β := by linarith
  have hβ16 : 16 ≤ β := le_trans (sixteen_le_β₀_Q5 d) hβ_Q5
  have hβ1 : 1 < β := by linarith
  have hβ_pos : 0 < β := by linarith
  intro X_inf E_inf tip_inf touches_inf Ω _ μ _ bells count_inf hbell_range hbell_meas hbell_poiss
    quiet_inf step_inf π hπ_meas hπ_flow orbit_inf hit_inf free_inf η0 i y0 one0 two0 rho0 mix0 lam0
    X_tor E_tor V_tor step_tor net_tor avg_tor len_tor
    W0 _ ρ _ N e t num_tor hOrd hMeas hPoiss run_tor endp_tor arc_tor test_tor dev_tor
  let M_β : ℝ := β + 1
  have hM_gt : b_wp < M_β := by dsimp only [M_β]; linarith
  obtain ⟨C_p, c_lam_lo, N_p, hCp_pos, _, _, hSpec_all⟩ := hwp hM_gt
  obtain ⟨N_q, hQ25_all⟩ := exists_N_q25_at_u_q hd
  obtain ⟨C_r, hCr_pos, N_r, hRates_all⟩ := all_local_rates_conv hd M_β
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Choose `K_cap = 2 * m` so the hop-tail term `< ε / 2`:
  let m_K : ℕ := max 1 (Nat.ceil (4 * (10 ^ 14 : ℝ) * 864 * Real.exp (2 * (d : ℝ) * β) / ε) + 1)
  let K_cap : ℕ := 2 * m_K
  have hm_K1 : 1 ≤ m_K := le_max_left _ _
  have hK2 : 2 ≤ K_cap := by dsimp only [K_cap]; omega
  have hK_tail : 2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 *
      (Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ (K_cap / 2)) < ε / 2 := by
    have hdiv2 : K_cap / 2 = m_K := by dsimp only [K_cap]; omega
    rw [hdiv2]
    have hsq := sq_div_two_pow_le hm_K1
    have hK_eq : (K_cap : ℝ) = ((2 * m_K : ℕ) : ℝ) := rfl
    have hm_gt : 4 * (10 ^ 14 : ℝ) * 864 * Real.exp (2 * (d : ℝ) * β) / ε < (m_K : ℝ) := by
      have h1 : Nat.ceil (4 * (10 ^ 14 : ℝ) * 864 * Real.exp (2 * (d : ℝ) * β) / ε) + 1 ≤ m_K := le_max_right _ _
      have h2 := Nat.le_ceil (4 * (10 ^ 14 : ℝ) * 864 * Real.exp (2 * (d : ℝ) * β) / ε)
      have h3 : (Nat.ceil (4 * (10 ^ 14 : ℝ) * 864 * Real.exp (2 * (d : ℝ) * β) / ε) : ℝ) + 1 ≤ (m_K : ℝ) := by
        exact_mod_cast h1
      linarith
    have hm_pos : (0 : ℝ) < (m_K : ℝ) := Nat.cast_pos.mpr hm_K1
    have hexp_pos : 0 < Real.exp (2 * (d : ℝ) * β) := Real.exp_pos _
    calc 2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 * (Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ m_K)
        = 2 * (10 ^ 14 : ℝ) * Real.exp (2 * (d : ℝ) * β) * (((2 * m_K : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ m_K) := by rw [hK_eq]; ring
      _ ≤ 2 * (10 ^ 14 : ℝ) * Real.exp (2 * (d : ℝ) * β) * (864 / (m_K : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 * (10 ^ 14 : ℝ) * 864 * Real.exp (2 * (d : ℝ) * β)) / (m_K : ℝ) := by ring
      _ < ε / 2 := by
          rw [div_lt_iff₀ hm_pos]
          have := (div_lt_iff₀ hε).mp hm_gt
          linarith
  -- Step 2: Assemble uniform multiplier `M_tot` for all `o_l(1)` terms:
  let C_win_pos : ℝ := max 1 (C_win d β)
  let M_scale : ℝ := 2 * (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 + 2 * (10 ^ 10 : ℝ) + 32000
  let B_rem : ℝ := M_scale * (131072 * (C_p + 1) + 100 * C_p + 100 * (2 : ℝ) ^ d + 100 * (16 * (d : ℝ) + 7) * C_win_pos + 100 * C_r ^ 2 + 200)
  have hBrem_pos : 0 < B_rem := by dsimp only [B_rem, M_scale, C_win_pos]; positivity
  let δ : ℝ := min (1 / 2) (ε / (4 * B_rem))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
  -- Step 3: Thresholds for `Z_fn(V)`, `a_loc`, `L₀_Q5`, and `hq2_lo`:
  have hchi_pos : 0 < chi_exp d := by
    unfold chi_exp
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_pos (by linarith) (by linarith)
  let B_q2 : ℝ := max 1 (4 * |B_boot d β| * (k_boot d β : ℝ) + 1)
  let Z_tgt : ℝ := max 1 (max ((max 1 C_p * (1 / (δ ^ 2)) * B_q2 ^ 2) ^ (1 / chi_exp d)) ((1 / δ) ^ (1 / chi_exp d)))
  obtain ⟨N_Z, hN_Z⟩ := exists_N_Z_fn_ge d hd Z_tgt
  let A_loc_req : ℝ := max 0 (max (Real.log (1 / δ)) (max (Real.exp (Real.exp 1)) (Real.exp ((2 * max 1 (1 / δ)) ^ 2))))
  let N_aloc : ℕ := Nat.ceil ((A_loc_req + 1) ^ 8)
  let N_V : ℕ := Nat.ceil (1 / δ)
  let N0 : ℕ := max (max (max N_p N_q) (max N_r N_Z)) (max (max N_aloc N_V) (L₀_Q5 d β))
  refine ⟨N0, fun l hl => ?_⟩
  have hl_p : N_p ≤ l := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hl
  have hl_q : N_q ≤ l := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hl
  have hl_r : N_r ≤ l := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hl
  have hl_Z : N_Z ≤ l := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hl
  have hl_aloc : N_aloc ≤ l := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hl
  have hl_V : N_V ≤ l := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hl
  have hl_L : L₀_Q5 d β ≤ l + 3 := by
    have : L₀_Q5 d β ≤ l := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hl)
    omega
  have hSpec := hSpec_all l β hl_p hβ_b (by dsimp only [M_β]; linarith)
  have hQ25_u := (hQ25_all l hl_q).2.2
  have hRates := hRates_all l β hl_r hβ1 hβ_Q5 (by dsimp only [M_β]; linarith)
    Ω μ bells hbell_range hbell_meas hbell_poiss π hπ_meas hπ_flow i
  rcases hRates with ⟨heta_r, hlam_r, hrho_r, hmix_r, hη_lo, hη_hi, hlam_bd, hrho_bd, hmix_bd⟩
  -- Deduce smallness of `Z_fn(V)^(-chi_exp d)`, `1/√k`, `1/√(√k)`, `1/V`, `Φ_fn(a_loc+1)`, `exp(-(a_loc+1))`:
  have hZV_ge : Z_tgt ≤ Z_fn (V d l : ℝ) := hN_Z l hl_Z
  have hZV_ge1 : 1 ≤ Z_fn (V d l : ℝ) := le_trans (le_max_left _ _) hZV_ge
  have hZpow_δ : (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ≤ δ := by
    have h1 : (1 / δ) ^ (1 / chi_exp d) ≤ Z_fn (V d l : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hZV_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 hchi_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hchi_pos.ne', Real.rpow_one] at h2
    have hZV_pos : 0 < Z_fn (V d l : ℝ) := by linarith only [hZV_ge1]
    rw [Real.rpow_neg hZV_pos.le, inv_eq_one_div]
    have h2' := (div_le_iff₀ hδ_pos).mp h2
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hZV_pos _)).mpr (by linarith only [h2'])
  have hZpow_sq : C_p * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ≤ δ ^ 2 / B_q2 ^ 2 := by
    have h1 : (max 1 C_p * (1 / δ ^ 2) * B_q2 ^ 2) ^ (1 / chi_exp d) ≤ Z_fn (V d l : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hZV_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 hchi_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hchi_pos.ne', Real.rpow_one] at h2
    have hB_pos : 0 < B_q2 := by dsimp only [B_q2]; positivity
    have hZV_pos : 0 < Z_fn (V d l : ℝ) := by linarith only [hZV_ge1]
    have hZchi_pos : 0 < (Z_fn (V d l : ℝ)) ^ (chi_exp d) := Real.rpow_pos_of_pos hZV_pos _
    rw [Real.rpow_neg hZV_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ hZchi_pos (sq_pos_of_pos hB_pos)]
    have hCp_le : C_p ≤ max 1 C_p := le_max_right _ _
    have h3 : max 1 C_p * B_q2 ^ 2 ≤ δ ^ 2 * (Z_fn (V d l : ℝ)) ^ (chi_exp d) := by
      have heq : max 1 C_p * (1 / δ ^ 2) * B_q2 ^ 2 = max 1 C_p * B_q2 ^ 2 / δ ^ 2 := by ring
      have h2' : max 1 C_p * B_q2 ^ 2 / δ ^ 2 ≤ (Z_fn (V d l : ℝ)) ^ (chi_exp d) := by
        linarith only [h2, heq]
      have h3' := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp h2'
      linarith only [h3']
    nlinarith only [hCp_le, h3, sq_nonneg B_q2]
  have hinv_V_δ : 1 / (V d l : ℝ) ≤ δ := by
    have hV_ge_l : (l : ℝ) ≤ (V d l : ℝ) := by
      unfold TorusModel.V
      have h1 : l ≤ (l + 3) ^ d := le_trans (by omega : l ≤ l + 3) (Nat.le_self_pow (by omega : d ≠ 0) (l + 3))
      exact_mod_cast h1
    have h1 : 1 / δ ≤ (V d l : ℝ) := ((Nat.le_ceil _).trans (Nat.cast_le.mpr hl_V)).trans hV_ge_l
    have h1' := (div_le_iff₀ hδ_pos).mp h1
    exact (div_le_iff₀ (Nat.cast_pos.mpr (V_pos d l))).mpr (by linarith only [h1'])
  have ha_ge : A_loc_req ≤ ((a_loc l + 1 : ℕ) : ℝ) := a_loc_ge_of_l (le_max_left _ _) hl_aloc
  have hPhi_δ : Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) ≤ δ :=
    phi_fn_le_of_large hd hδ_pos (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ha_ge)
  have hexp_δ : Real.exp (-((a_loc l + 1 : ℕ) : ℝ)) ≤ δ := by
    have hlog : Real.log (1 / δ) ≤ ((a_loc l + 1 : ℕ) : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha_ge
    calc Real.exp (-((a_loc l + 1 : ℕ) : ℝ)) ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith only [hlog])
      _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have h2Bδ : 2 * B_rem * δ ≤ ε / 2 := by
    have hδ_le : δ ≤ ε / (4 * B_rem) := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ 2 * B_rem)
    have h2 : 2 * B_rem * (ε / (4 * B_rem)) = ε / 2 := by field_simp [hBrem_pos.ne']; ring
    linarith only [h1, h2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)]
  have hbridge := integral_dev_sup_sq_le (d := d) (l := l) (by omega) hβ_pos η0 lam0 rho0 mix0 ρ (N l) (e l) (t l)
    (hOrd l) (hMeas l) (hPoiss l)
  exact hbridge.trans_lt (combined_dev_bound_lt_eps hd hK2 hβ_Q5 hCp_pos hCr_pos hε hδ_pos hδ_le1
    hK_tail h2Bδ hSpec hQ25_u hl_L hZpow_δ hZpow_sq hinv_V_δ hPhi_δ hexp_δ
    heta_r hlam_r hrho_r hmix_r hη_lo hη_hi hlam_bd hrho_bd hmix_bd)
