import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly2A
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock3A

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 1200000 in
lemma blk_L_box_bound (hRH : RiemannHypothesis) {K k : ℕ} {δ B1_prev : ℝ}
    {ω : BlkIdx K → Bool} {L_sqf L_pow2 L_adj : ℂ → ℂ}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ))
    (ht : BlkThresholds K k δ B1_prev)
    (hgood4 : ∀ ij ∈ Finset.range (⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ + 1) ×ˢ
        Finset.range (2 * ⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ + 1),
      ‖∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^
        (-((((1 / 100 : ℝ) + δ + (ij.1 : ℝ) * (((k : ℝ) + 2) / (⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ : ℝ)) : ℝ) : ℂ) +
          ((-((k : ℝ) + 2) + (ij.2 : ℝ) * (((k : ℝ) + 2) / (⌈((k : ℝ) + 2) * ((K ^ 2 : ℕ) : ℝ)⌉₊ : ℝ)) : ℝ) : ℂ) * Complex.I))‖ ≤
        (1 / 2 : ℝ) ^ (k + 5))
    (hcard_ω_N : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤
      3 * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50))
    (hsum_q_le : ∑ e : BlkIdx K, qBlk K k e ≤ 3 * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50))
    (hL_sqf_an : ∀ z : ℂ, 1 / 100 < z.re → AnalyticAt ℂ L_sqf z)
    (hL_pow2_an : ∀ z : ℂ, 1 / 100 < z.re → AnalyticAt ℂ L_pow2 z ∧ ‖L_pow2 z‖ ≤ 6 * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50 - 2 * z.re))
    (hL_sqf_err : ∀ z : ℂ, 1 / 100 < z.re →
      ‖L_sqf z - ∑ e : BlkIdx K, ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z)‖ ≤
        6 * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50 - 2 * z.re))
    (hadj_LS : ∀ s : ℂ, 1 / 100 < s.re → AnalyticAt ℂ (fun z => Complex.exp (L_adj z)) s ∧
      ‖L_adj s‖ ≤ 2048 * ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/125)) :
    ∀ s : ℂ, 1 / 100 + δ < s.re → s.re < (k : ℝ) + 2 → |s.im| < (k : ℝ) + 2 →
      AnalyticAt ℂ (fun z => L_sqf z + L_pow2 z + Complex.log (Complex.exp (L_adj z))) s ∧
      ‖L_sqf s + L_pow2 s + Complex.log (Complex.exp (L_adj s))‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := by
  have hb := aBox_bounds hK_exp
  have hqb := q_bounds hRH hK_exp ht.hkp_L
  have hbb := blk_basic_bounds hK_exp
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hL_pos : 0 < L := by linarith [hb.hlogN]
  have hδ_pos := ht.hδ_pos
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 8) := one_le_pow₀ (by norm_num)
  have hB1_ge1 : (1 : ℝ) ≤ max 1 B1_prev := le_max_left 1 B1_prev
  have hk20_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 20) ^ 2 := by nlinarith
  have hm_ge2 : ∀ e : BlkIdx K, 2 ≤ mBlk K e := fun e => by
    have : (2 : ℝ) ≤ (mBlk K e : ℝ) :=
      (by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (2:ℝ) ≤ N).trans (hbb.1 e).1
    exact_mod_cast this
  have hN_2δ : 48 * (2 : ℝ) ^ (k + 2) ≤ N ^ (2 * δ) := by
    have hlog_ge : (10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 ≤ L := by
      refine le_trans ?_ ht.hlog; unfold logThresholdBlk
      rw [show (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 / etaScaleBlk k ^ 4 =
        (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 by rw [one_div, inv_pow, div_eq_mul_inv]]
      have hu : 1 ≤ (uCutBlk k) ^ 4 := one_le_pow₀ (uCutBlk_ge1 k)
      have hnn : 0 ≤ (1 / etaScaleBlk k) ^ 4 := pow_nonneg (div_nonneg zero_le_one (etaScaleBlk_pos k).le) 4
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (by nlinarith only [hu] : (10 : ℝ) ^ 50 ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4)
          (pow_nonneg (by linarith) 52)) hnn
    have he_ge : (2 : ℝ) ^ (k + 2) ≤ 1 / etaScaleBlk k := by
      unfold etaScaleBlk; rw [one_div, one_div, inv_inv]
      linarith [pow_pos (by norm_num : (0:ℝ) < 2) (k + 2)]
    have hlin : 48 * (2 : ℝ) ^ (k + 2) ≤ 2 * δ * L := by
      rw [ht.hδ_eq, show 2 * (1 / ((k : ℝ) + 10)) * L = 2 * L / ((k : ℝ) + 10) by ring,
        le_div_iff₀ (by positivity)]
      have h1 : 24 * ((k : ℝ) + 10) ≤ (10 : ℝ) ^ 50 * kp ^ 52 := by
        have hk1 : (k : ℝ) + 10 ≤ 10 * kp := by dsimp only [kp]; push_cast; linarith
        have hk2 : kp ≤ kp ^ 52 := le_self_pow₀ hkp1 (by norm_num)
        calc 24 * ((k : ℝ) + 10) ≤ 240 * kp := by linarith
          _ ≤ (10 : ℝ) ^ 50 * kp ^ 52 := by gcongr; norm_num
      have h2 : (2 : ℝ) ^ (k + 2) ≤ (1 / etaScaleBlk k) ^ 4 :=
        he_ge.trans (le_self_pow₀ (by have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith) (by norm_num))
      calc 48 * (2 : ℝ) ^ (k + 2) * ((k : ℝ) + 10)
          = 2 * (24 * ((k : ℝ) + 10) * (2 : ℝ) ^ (k + 2)) := by ring
        _ ≤ 2 * ((10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4) := by gcongr
        _ ≤ 2 * L := by linarith
    calc 48 * (2 : ℝ) ^ (k + 2) ≤ 2 * δ * L := hlin
      _ ≤ Real.exp (2 * δ * L) := by linarith [Real.add_one_le_exp (2 * δ * L)]
      _ = N ^ (2 * δ) := by rw [Real.rpow_def_of_pos hN_pos, mul_comm]
  let G : ℕ := ⌈((k : ℝ) + 2) * N⌉₊
  let gridPt : ℕ × ℕ → ℂ := fun ij =>
    (((1 / 100 : ℝ) + δ + (ij.1 : ℝ) * (((k : ℝ) + 2) / (G : ℝ)) : ℝ) : ℂ) +
    ((-((k : ℝ) + 2) + (ij.2 : ℝ) * (((k : ℝ) + 2) / (G : ℝ)) : ℝ) : ℂ) * Complex.I
  let gridSet : Finset (ℕ × ℕ) := Finset.range (G + 1) ×ˢ Finset.range (2 * G + 1)
  let L_blk : ℂ → ℂ := fun z => L_sqf z + L_pow2 z + Complex.log (Complex.exp (L_adj z))
  have hblk_L_box : ∀ s : ℂ, 1 / 100 + δ < s.re → s.re < (k : ℝ) + 2 → |s.im| < (k : ℝ) + 2 →
      AnalyticAt ℂ L_blk s ∧ ‖L_blk s‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun s hs_lo hs_hi hs_im => by
    have hs100 : 1 / 100 < s.re := by linarith
    have h2048_small : 2048 * N ^ (-(1:ℝ)/125) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      have hbig : 16384 * (2 : ℝ) ^ (k + 2) ≤ N ^ ((1:ℝ)/125) := by
        have h2p : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc 16384 * (2 : ℝ) ^ (k + 2)
            ≤ 10 ^ 50 * (2 : ℝ) ^ (k + 8) * 1 * 1 := by
              rw [mul_one, mul_one]; exact mul_le_mul (by norm_num) h2p (by positivity) (by positivity)
          _ ≤ 10 ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hB1_ge1 (by positivity)) hk20_ge1 zero_le_one (by positivity)
          _ ≤ N ^ ((1:ℝ)/125) := ht.hN_1000.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
      rw [show -(1:ℝ)/125 = -((1:ℝ)/125) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
        show (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) = (8 * (2 : ℝ) ^ (k + 2))⁻¹ by rw [one_div (2 : ℝ), inv_pow]; ring,
        div_le_iff₀ (by positivity)]
      calc (2048 : ℝ) = (8 * (2 : ℝ) ^ (k + 2))⁻¹ * (16384 * (2 : ℝ) ^ (k + 2)) := by field_simp; ring
        _ ≤ (8 * (2 : ℝ) ^ (k + 2))⁻¹ * N ^ ((1:ℝ)/125) := by gcongr
    have hlog_exp_eq : ∀ z : ℂ, 1 / 100 < z.re → Complex.log (Complex.exp (L_adj z)) = L_adj z := fun z hz => by
      have hbd := (hadj_LS z hz).2
      have h14 : 2048 * N ^ (-(1:ℝ)/125) ≤ 1 / 4 := by
        refine h2048_small.trans ?_
        have : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have him : |(L_adj z).im| < Real.pi :=
        ((Complex.abs_im_le_norm _).trans (hbd.trans h14)).trans_lt (by linarith [Real.pi_gt_three])
      exact Complex.log_exp (by linarith [(abs_lt.mp him).1]) (by linarith [(abs_lt.mp him).2])
    have hslit_adj : Complex.exp (L_adj s) ∈ Complex.slitPlane := by
      left
      have hbd := (hadj_LS s hs100).2
      have h14 : 2048 * N ^ (-(1:ℝ)/125) ≤ 1 / 4 := by
        refine h2048_small.trans ?_
        have : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by
        have := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hbd.trans h14))).1; linarith [Real.pi_gt_three], by
        have := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hbd.trans h14))).2; linarith [Real.pi_gt_three]⟩)
    have han : AnalyticAt ℂ L_blk s :=
      ((hL_sqf_an s hs100).add (hL_pow2_an s hs100).1).add ((hadj_LS s hs100).1.clog hslit_adj)
    -- 1. `E1Sum` bound on box
    have hs_norm : ‖s‖ ≤ 2 * ((k : ℝ) + 2) := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ ((k : ℝ) + 2) + ((k : ℝ) + 2) := add_le_add (abs_le.mpr ⟨by linarith, hs_hi.le⟩) hs_im.le
        _ = 2 * ((k : ℝ) + 2) := by ring
    have hsa : 8 * aBox K * ‖s‖ ≤ 1 := by
      have h16 : 16 * ((k : ℝ) + 2) ≤ N ^ ((1:ℝ)/8) := by
        have hlin : (k : ℝ) + 2 ≤ ((k : ℝ) + 20) ^ 2 := by nlinarith only [hk_nn]
        calc 16 * ((k : ℝ) + 2) ≤ 16 * 1 * 1 * ((k : ℝ) + 20) ^ 2 := by linarith only [hlin]
          _ ≤ 16 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h2k_ge1 (by norm_num)) hB1_ge1 zero_le_one (by positivity)) (sq_nonneg _)
          _ ≤ N ^ ((1:ℝ)/8) := ht.h2k_le_N 16 (1 / 8) (by norm_num) (by norm_num) (by norm_num)
      calc 8 * aBox K * ‖s‖ ≤ 8 * N ^ (-(1:ℝ)/8) * (2 * ((k : ℝ) + 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hb.ha_rpow (by norm_num)) hs_norm (norm_nonneg _) (by positivity)
        _ = (16 * ((k : ℝ) + 2)) * N ^ (-(1:ℝ)/8) := by ring
        _ ≤ N ^ ((1:ℝ)/8) * N ^ (-(1:ℝ)/8) := mul_le_mul_of_nonneg_right h16 (by positivity)
        _ = 1 := by rw [← Real.rpow_add hN_pos]; norm_num
    have hE1_bd : ‖E1Sum K k s‖ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      have hcp := E1Sum_compact_bound hRH hK_exp ht.hkp_L hs100 hsa
      have hlp := log_pow_le_rpow hN_ge1 (k := 5) (by norm_num) (α := 1 / 50) (by norm_num)
      rw [Nat.cast_ofNat, show (5 : ℝ) / (1 / 50) = 250 by norm_num] at hlp
      have hbig : 4 * 4 * (10 : ℝ) ^ 7 * (1 + 2 * ((k : ℝ) + 2)) * (250 : ℝ) ^ 5 * (2 : ℝ) ^ (k + 2) ≤ N ^ ((11:ℝ)/50) := by
        have h2p : (2 : ℝ) ^ (k + 2) ≤ (2 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hc : 4 * 4 * (10 : ℝ) ^ 7 * (250 : ℝ) ^ 5 * (1 + 2 * ((k : ℝ) + 2)) ≤ (10 : ℝ) ^ 24 * ((k : ℝ) + 20) ^ 2 := by
          have hk2 : 1 + 2 * ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 20) ^ 2 := by nlinarith only [hk_nn]
          calc 4 * 4 * (10 : ℝ) ^ 7 * (250 : ℝ) ^ 5 * (1 + 2 * ((k : ℝ) + 2))
              ≤ 4 * 4 * (10 : ℝ) ^ 7 * (250 : ℝ) ^ 5 * (2 * ((k : ℝ) + 20) ^ 2) := by gcongr
            _ = (4 * 4 * (10 : ℝ) ^ 7 * (250 : ℝ) ^ 5 * 2) * ((k : ℝ) + 20) ^ 2 := by ring
            _ ≤ (10 : ℝ) ^ 24 * ((k : ℝ) + 20) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        calc 4 * 4 * (10 : ℝ) ^ 7 * (1 + 2 * ((k : ℝ) + 2)) * (250 : ℝ) ^ 5 * (2 : ℝ) ^ (k + 2)
            = (4 * 4 * (10 : ℝ) ^ 7 * (250 : ℝ) ^ 5 * (1 + 2 * ((k : ℝ) + 2))) * (2 : ℝ) ^ (k + 2) := by ring
          _ ≤ ((10 : ℝ) ^ 24 * ((k : ℝ) + 20) ^ 2) * (2 : ℝ) ^ (k + 8) := by gcongr
          _ = (10 : ℝ) ^ 24 * (2 : ℝ) ^ (k + 8) * 1 * ((k : ℝ) + 20) ^ 2 := by ring
          _ ≤ (10 : ℝ) ^ 24 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB1_ge1 (by positivity)) (sq_nonneg _)
          _ ≤ N ^ ((11:ℝ)/50) := ht.h2k_le_N ((10 : ℝ) ^ 24) (11 / 50) (by norm_num) (by norm_num) (by norm_num)
      refine hcp.trans ?_
      calc 4 * 10 ^ 7 * (1 + ‖s‖) * (Real.log N) ^ 5 * N ^ (-(6:ℝ)/25)
          ≤ 4 * 10 ^ 7 * (1 + 2 * ((k : ℝ) + 2)) * ((250 : ℝ) ^ 5 * N ^ ((1:ℝ)/50)) * N ^ (-(6:ℝ)/25) := by gcongr
        _ = (4 * 10 ^ 7 * (1 + 2 * ((k : ℝ) + 2)) * (250 : ℝ) ^ 5) * N ^ (-(11:ℝ)/50) := by
            have hpow : N ^ ((1:ℝ)/50) * N ^ (-(6:ℝ)/25) = N ^ (-(11:ℝ)/50) := by
              rw [← Real.rpow_add hN_pos]; congr 1; norm_num
            calc 4 * 10 ^ 7 * (1 + 2 * ((k : ℝ) + 2)) * ((250 : ℝ) ^ 5 * N ^ ((1:ℝ)/50)) * N ^ (-(6:ℝ)/25)
                = (4 * 10 ^ 7 * (1 + 2 * ((k : ℝ) + 2)) * (250 : ℝ) ^ 5) * (N ^ ((1:ℝ)/50) * N ^ (-(6:ℝ)/25)) := by ring
              _ = (4 * 10 ^ 7 * (1 + 2 * ((k : ℝ) + 2)) * (250 : ℝ) ^ 5) * N ^ (-(11:ℝ)/50) := by rw [hpow]
        _ ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) * (N ^ ((11:ℝ)/50) * N ^ (-(11:ℝ)/50)) := by
            have hinv : (4 * 10 ^ 7 * (1 + 2 * ((k : ℝ) + 2)) * (250 : ℝ) ^ 5) ≤
                ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 2)) * N ^ ((11:ℝ)/50) := by
              rw [one_div (2 : ℝ), inv_pow,
                show (1 / 4 : ℝ) * ((2 : ℝ) ^ (k + 2))⁻¹ * N ^ ((11:ℝ)/50) =
                  N ^ ((11:ℝ)/50) / (4 * (2 : ℝ) ^ (k + 2)) by ring, le_div_iff₀ (by positivity)]
              linarith only [hbig]
            exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq (by ring)
        _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by rw [← Real.rpow_add hN_pos]; norm_num
    -- 2. Random sum bound via grid + Lipschitz
    have hrand_bd : ‖∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      have hG_pos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity : (0 : ℝ) < ((k : ℝ) + 2) * N))
      have hG_ge : ((k : ℝ) + 2) * N ≤ (G : ℝ) := Nat.le_ceil _
      let i : ℕ := ⌊(s.re - (1 / 100 + δ)) * (G : ℝ) / ((k : ℝ) + 2)⌋₊
      let j : ℕ := ⌊(s.im + ((k : ℝ) + 2)) * (G : ℝ) / ((k : ℝ) + 2)⌋₊
      have hi_le : i ≤ G := Nat.floor_le_of_le (by
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hs_hi, hG_pos, hδ_pos])
      have hj_le : j ≤ 2 * G := Nat.floor_le_of_le (by
        rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith only [(abs_lt.mp hs_im).2, hG_pos])
      have hij : (i, j) ∈ gridSet := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hstep_le : ((k : ℝ) + 2) / (G : ℝ) ≤ 1 / N := by
        rw [div_le_div_iff₀ hG_pos hN_pos]; linarith only [hG_ge]
      have hre_diff : 0 ≤ s.re - (gridPt (i, j)).re ∧ s.re - (gridPt (i, j)).re ≤ 1 / N := by
        have hg_re : (gridPt (i, j)).re = 1 / 100 + δ + (i : ℝ) * (((k : ℝ) + 2) / (G : ℝ)) := by
          dsimp only [gridPt]; simp [Complex.add_re, Complex.mul_re]
        rw [hg_re]
        have hlo : (i : ℝ) ≤ (s.re - (1 / 100 + δ)) * (G : ℝ) / ((k : ℝ) + 2) :=
          Nat.floor_le (div_nonneg (mul_nonneg (by linarith only [hs_lo]) hG_pos.le) (by positivity))
        have hhi : (s.re - (1 / 100 + δ)) * (G : ℝ) / ((k : ℝ) + 2) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm1 := mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ ((k : ℝ) + 2) / (G : ℝ))
        have hm2 := mul_lt_mul_of_pos_right hhi (by positivity : 0 < ((k : ℝ) + 2) / (G : ℝ))
        have hc : (s.re - (1 / 100 + δ)) * (G : ℝ) / ((k : ℝ) + 2) * (((k : ℝ) + 2) / (G : ℝ)) = s.re - (1 / 100 + δ) := by
          field_simp
        rw [hc] at hm1 hm2; exact ⟨by linarith only [hm1], by linarith only [hm2, hstep_le]⟩
      have him_diff : 0 ≤ s.im - (gridPt (i, j)).im ∧ s.im - (gridPt (i, j)).im ≤ 1 / N := by
        have hg_im : (gridPt (i, j)).im = -((k : ℝ) + 2) + (j : ℝ) * (((k : ℝ) + 2) / (G : ℝ)) := by
          dsimp only [gridPt]; simp [Complex.add_im, Complex.mul_im]
        rw [hg_im]
        have hlo : (j : ℝ) ≤ (s.im + ((k : ℝ) + 2)) * (G : ℝ) / ((k : ℝ) + 2) :=
          Nat.floor_le (div_nonneg (mul_nonneg (by linarith only [(abs_lt.mp hs_im).1]) hG_pos.le) (by positivity))
        have hhi : (s.im + ((k : ℝ) + 2)) * (G : ℝ) / ((k : ℝ) + 2) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have hm1 := mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ ((k : ℝ) + 2) / (G : ℝ))
        have hm2 := mul_lt_mul_of_pos_right hhi (by positivity : 0 < ((k : ℝ) + 2) / (G : ℝ))
        have hc : (s.im + ((k : ℝ) + 2)) * (G : ℝ) / ((k : ℝ) + 2) * (((k : ℝ) + 2) / (G : ℝ)) = s.im + ((k : ℝ) + 2) := by
          field_simp
        rw [hc] at hm1 hm2; exact ⟨by linarith only [hm1], by linarith only [hm2, hstep_le]⟩
      have hdist : ‖s - gridPt (i, j)‖ ≤ 2 / N := by
        calc ‖s - gridPt (i, j)‖ ≤ |s.re - (gridPt (i, j)).re| + |s.im - (gridPt (i, j)).im| :=
              Complex.norm_le_abs_re_add_abs_im _
          _ ≤ 1 / N + 1 / N := add_le_add (by rw [abs_of_nonneg hre_diff.1]; exact hre_diff.2)
              (by rw [abs_of_nonneg him_diff.1]; exact him_diff.2)
          _ = 2 / N := by ring
      set g : ℂ → ℂ := fun w => ∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-w)
      have hlog9 : Real.log (9 * N) ≤ 2 * Real.log N := by
        have h9 : (9 : ℝ) ≤ N := by linarith only [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
        have : 9 * N ≤ N ^ 2 := by nlinarith only [h9]
        have := Real.log_le_log (by positivity) this; rwa [Real.log_pow, Nat.cast_ofNat] at this
      have hder_bd : ∀ w : ℂ, 1 / 100 + δ ≤ w.re →
          ‖∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) * (-Complex.log (mBlk K e : ℂ) * (mBlk K e : ℂ) ^ (-w))‖ ≤
            12 * Real.log N * N ^ ((1:ℝ)/100 - δ) := fun w hw => by
        calc _ ≤ ∑ e : BlkIdx K, |etaE (qBlk K k) e ω| * (Real.log (9 * N) * N ^ (-(1/100 + δ))) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
              have hm_pos : 0 < mBlk K e := by have := hm_ge2 e; omega
              have hm_posR : (0 : ℝ) < (mBlk K e : ℝ) := by exact_mod_cast hm_pos
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hbb.2.1 e, mul_one,
                norm_mul, norm_neg, show (mBlk K e : ℂ) = ((mBlk K e : ℝ) : ℂ) by push_cast; rfl,
                ← Complex.ofReal_log hm_posR.le, Complex.norm_real,
                Real.norm_of_nonneg (Real.log_nonneg (by linarith only [hN_ge1, (hbb.1 e).1])),
                Complex.norm_cpow_eq_rpow_re_of_pos hm_posR, Complex.neg_re]
              exact mul_le_mul_of_nonneg_left (mul_le_mul
                (Real.log_le_log hm_posR (hbb.1 e).2)
                ((Real.rpow_le_rpow_of_nonpos hN_pos (hbb.1 e).1 (by linarith only [hw, hδ_pos])).trans
                  (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hw])))
                (by positivity) (Real.log_nonneg (by linarith only [hN_ge1]))) (abs_nonneg _)
          _ = (∑ e : BlkIdx K, |etaE (qBlk K k) e ω|) * (Real.log (9 * N) * N ^ (-(1/100 + δ))) := (Finset.sum_mul _ _ _).symm
          _ ≤ (6 * N ^ ((1:ℝ)/50)) * (2 * Real.log N * N ^ (-(1/100 + δ))) := by
              have hlog9_nn : 0 ≤ Real.log (9 * N) := Real.log_nonneg (by linarith only [hN_ge1])
              refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right hlog9 (Real.rpow_nonneg hN_pos.le _))
                (mul_nonneg hlog9_nn (Real.rpow_nonneg hN_pos.le _)) (by positivity)
              have hsum_abs : ∑ e : BlkIdx K, |etaE (qBlk K k) e ω| ≤
                  ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) + ∑ e : BlkIdx K, qBlk K k e := by
                have hpt : ∀ e : BlkIdx K, |etaE (qBlk K k) e ω| ≤ (if ω e = true then (1 : ℝ) else 0) + qBlk K k e := fun e => by
                  unfold etaE; cases ω e
                  · simp [abs_of_nonneg (hqb.hq01 e).1]
                  · simp [abs_of_nonneg (by linarith only [(hqb.hq01 e).2] : 0 ≤ 1 - qBlk K k e)]; linarith only [(hqb.hq01 e).1]
                refine (Finset.sum_le_sum fun e _ => hpt e).trans_eq ?_
                rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
              linarith only [hsum_abs, hcard_ω_N, hsum_q_le]
          _ = 12 * Real.log N * N ^ ((1:ℝ)/100 - δ) := by
              have : N ^ ((1:ℝ)/50) * N ^ (-(1/100 + δ)) = N ^ ((1:ℝ)/100 - δ) := by
                rw [← Real.rpow_add hN_pos]; congr 1; ring
              linear_combination 12 * Real.log N * this
      have hseg_hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ => g (gridPt (i, j) + (u : ℂ) * (s - gridPt (i, j))))
            ((∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) *
              (-Complex.log (mBlk K e : ℂ) * (mBlk K e : ℂ) ^ (-(gridPt (i, j) + (t : ℂ) * (s - gridPt (i, j)))))) *
              (s - gridPt (i, j))) t := fun t _ => by
        dsimp only [g]
        have hu : HasDerivAt (fun u : ℝ => gridPt (i, j) + (u : ℂ) * (s - gridPt (i, j))) (s - gridPt (i, j)) t := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (s - gridPt (i, j))).const_add (gridPt (i, j))
        have hsum_d : HasDerivAt (fun u : ℝ => ∑ e : BlkIdx K,
            ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) *
              (mBlk K e : ℂ) ^ (-(gridPt (i, j) + (u : ℂ) * (s - gridPt (i, j)))))
            (∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) *
              (-Complex.log (mBlk K e : ℂ) * (mBlk K e : ℂ) ^ (-(gridPt (i, j) + (t : ℂ) * (s - gridPt (i, j)))) *
                (s - gridPt (i, j)))) t := by
          refine HasDerivAt.fun_sum fun e _ => ?_
          have hm0 : (mBlk K e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm_ge2 e; omega)
          have hcp : HasDerivAt (fun u : ℝ => (mBlk K e : ℂ) ^ (-(gridPt (i, j) + (u : ℂ) * (s - gridPt (i, j)))))
              (-Complex.log (mBlk K e : ℂ) * (mBlk K e : ℂ) ^ (-(gridPt (i, j) + (t : ℂ) * (s - gridPt (i, j)))) *
                (s - gridPt (i, j))) t := by
            have heq : (fun u : ℝ => (mBlk K e : ℂ) ^ (-(gridPt (i, j) + (u : ℂ) * (s - gridPt (i, j))))) =
                fun u : ℝ => Complex.exp (Complex.log (mBlk K e : ℂ) * (-(gridPt (i, j) + (u : ℂ) * (s - gridPt (i, j))))) := by
              ext u; rw [Complex.cpow_def_of_ne_zero hm0]
            rw [heq]
            refine ((hu.neg.const_mul (Complex.log (mBlk K e : ℂ))).cexp).congr_deriv ?_
            rw [← Complex.cpow_def_of_ne_zero hm0]; simp only [Pi.neg_apply]; ring
          exact hcp.const_mul _
        exact hsum_d.congr_deriv (by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring)
      have hlip : ‖g s - g (gridPt (i, j))‖ ≤ (1 / 2 : ℝ) ^ (k + 5) := by
        have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun u : ℝ => g (gridPt (i, j) + (u : ℂ) * (s - gridPt (i, j))))
          (fun t ht => (hseg_hd t ht).hasDerivWithinAt)
          (C := 12 * Real.log N * N ^ ((1:ℝ)/100 - δ) * (2 / N))
          (fun t ht => by
            rw [norm_mul]
            have hw_re : 1 / 100 + δ ≤ (gridPt (i, j) + (t : ℂ) * (s - gridPt (i, j))).re := by
              simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
              have hg_re : 1 / 100 + δ ≤ (gridPt (i, j)).re := by
                dsimp only [gridPt]; simp [Complex.add_re, Complex.mul_re]
                exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith only [hk_nn]) hG_pos.le)
              nlinarith only [ht.1, hre_diff.1, hg_re]
            exact mul_le_mul (hder_bd _ hw_re) hdist (norm_nonneg _) (by positivity))
          (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        have hsub : ‖g s - g (gridPt (i, j))‖ ≤ 24 * Real.log N * N ^ (-(99:ℝ)/100) := by
          simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, norm_one, mul_one] at hmv
          refine hmv.trans ?_
          have : 12 * Real.log N * N ^ ((1:ℝ)/100 - δ) * (2 / N) = 24 * Real.log N * N ^ (-(99:ℝ)/100 - δ) := by
            have hpow : N ^ ((1:ℝ)/100 - δ) * N⁻¹ = N ^ (-(99:ℝ)/100 - δ) := by
              rw [show N⁻¹ = N ^ (-(1:ℝ)) by rw [Real.rpow_neg_one], ← Real.rpow_add hN_pos]; congr 1; ring
            calc 12 * Real.log N * N ^ ((1:ℝ)/100 - δ) * (2 / N)
                = 24 * Real.log N * (N ^ ((1:ℝ)/100 - δ) * N⁻¹) := by ring
              _ = 24 * Real.log N * N ^ (-(99:ℝ)/100 - δ) := by rw [hpow]
          rw [this]; exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hδ_pos])) (by positivity)
        have hlp := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := 1 / 2) (by norm_num)
        simp only [pow_one, Nat.cast_one, show (1 : ℝ) / (1 / 2) = 2 by norm_num] at hlp
        have h48 : 48 * (2 : ℝ) ^ (k + 5) ≤ N ^ ((49:ℝ)/100) := by
          have h2p : (2 : ℝ) ^ (k + 5) ≤ (2 : ℝ) ^ (k + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
          calc 48 * (2 : ℝ) ^ (k + 5) = 48 * (2 : ℝ) ^ (k + 5) * 1 * 1 := by ring
            _ ≤ 48 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * ((k : ℝ) + 20) ^ 2 :=
                mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2p (by norm_num)) hB1_ge1 zero_le_one (by positivity))
                  hk20_ge1 zero_le_one (by positivity)
            _ ≤ N ^ ((49:ℝ)/100) := ht.h2k_le_N 48 (49 / 100) (by norm_num) (by norm_num) (by norm_num)
        refine hsub.trans ?_
        calc 24 * Real.log N * N ^ (-(99:ℝ)/100) ≤ 24 * (2 * N ^ ((1:ℝ)/2)) * N ^ (-(99:ℝ)/100) := by gcongr
          _ = 48 * N ^ (-(49:ℝ)/100) := by
              have hpow : N ^ ((1:ℝ)/2) * N ^ (-(99:ℝ)/100) = N ^ (-(49:ℝ)/100) := by
                rw [← Real.rpow_add hN_pos]; congr 1; norm_num
              calc 24 * (2 * N ^ ((1:ℝ)/2)) * N ^ (-(99:ℝ)/100)
                  = 48 * (N ^ ((1:ℝ)/2) * N ^ (-(99:ℝ)/100)) := by ring
                _ = 48 * N ^ (-(49:ℝ)/100) := by rw [hpow]
          _ ≤ (1 / 2 : ℝ) ^ (k + 5) := by
              rw [show (-(49:ℝ)/100 : ℝ) = -((49:ℝ)/100) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
                one_div (2 : ℝ), inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              linarith only [h48]
      have : g s = g (gridPt (i, j)) + (g s - g (gridPt (i, j))) := by ring
      calc ‖g s‖ = ‖g (gridPt (i, j)) + (g s - g (gridPt (i, j)))‖ := by rw [← this]
        _ ≤ ‖g (gridPt (i, j))‖ + ‖g s - g (gridPt (i, j))‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) ^ (k + 5) + (1 / 2 : ℝ) ^ (k + 5) := add_le_add (hgood4 _ hij) hlip
        _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by ring
    -- 3. Combine the 5 pieces of `L_blk s`
    have hsplit_s : ∑ e : BlkIdx K, ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s) =
        E1Sum K k s + ∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s) := by
      unfold E1Sum; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have : (if ω e then sgnBlk K e else 0) = qBlk K k e * sgnBlk K e + etaE (qBlk K k) e ω * sgnBlk K e := by
        unfold etaE; cases ω e <;> simp <;> ring
      rw [this]; push_cast; ring
    have h6_bd : 6 * N ^ ((1:ℝ)/50 - 2 * s.re) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith only [hs_lo] : (1:ℝ)/50 - 2 * s.re ≤ -(2 * δ))) (by norm_num)).trans ?_
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
        show (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) = (8 * (2 : ℝ) ^ (k + 2))⁻¹ by rw [one_div (2 : ℝ), inv_pow]; ring,
        div_le_iff₀ (by positivity)]
      calc (6 : ℝ) = (8 * (2 : ℝ) ^ (k + 2))⁻¹ * (48 * (2 : ℝ) ^ (k + 2)) := by field_simp; ring
        _ ≤ (8 * (2 : ℝ) ^ (k + 2))⁻¹ * N ^ (2 * δ) := by gcongr
    have hadj_bd : ‖Complex.log (Complex.exp (L_adj s))‖ ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      rw [hlog_exp_eq s hs100]
      exact (hadj_LS s hs100).2.trans h2048_small
    have hLsqf_norm : ‖L_sqf s‖ ≤ (5 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
      have he := (hL_sqf_err s hs100).trans h6_bd
      calc ‖L_sqf s‖
          = ‖(L_sqf s - ∑ e : BlkIdx K, ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)) +
              (E1Sum K k s + ∑ e : BlkIdx K, ((etaE (qBlk K k) e ω * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s))‖ := by
                rw [← hsplit_s, sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add he (norm_add_le _ _))
        _ ≤ _ := by linarith
    refine ⟨han, ?_⟩
    dsimp only [L_blk]
    calc _ ≤ ‖L_sqf s‖ + ‖L_pow2 s‖ + ‖Complex.log (Complex.exp (L_adj s))‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (5 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) + (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) +
            (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := add_le_add (add_le_add hLsqf_norm ((hL_pow2_an s hs100).2.trans h6_bd)) hadj_bd
      _ ≤ (1 / 2 : ℝ) ^ (k + 2) := by linarith [show 0 ≤ (1 / 2 : ℝ) ^ (k + 2) by positivity]
  exact hblk_L_box

end BH04
end