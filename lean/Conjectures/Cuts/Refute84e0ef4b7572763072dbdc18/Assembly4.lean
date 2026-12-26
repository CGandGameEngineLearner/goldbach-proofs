import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly2
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly3
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly4A
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly4B
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly4C

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 2400000 in
/-- Existence of a single verified `Bh04` block `BlockData k prev_end B1_prev avoid` under `RH`. -/
lemma single_block_exists (hRH : RiemannHypothesis) (k prev_end : ℕ) (B1_prev : ℝ) (avoid : ℕ → Prop)
    (havoid : ∀ m : ℕ, k ≤ m → ∀ L : ℕ, 2 * m + 2 ≤ L → ((Finset.Icc L (L + 2 * m + 1)).filter avoid).card ≤ m) :
    Nonempty (BlockData k prev_end B1_prev avoid) := by
  let s : ℕ := ⌈max 1 B1_prev⌉₊
  let k' : ℕ := k + s
  have hB1_pow : max 1 B1_prev ≤ (2 : ℝ) ^ s :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le)
  have havoid' : ∀ L : ℕ, 2 * k' + 2 ≤ L → ((Finset.Icc L (L + 2 * k' + 1)).filter avoid).card ≤ k' :=
    havoid k' (by omega)
  set δ' : ℝ := 1 / ((k' : ℝ) + 10)
  have hδ' : δ' = 1 / ((k' : ℝ) + 10) := rfl
  let K : ℕ := max (max (max ⌈Real.exp 20000⌉₊ ⌈Real.exp (logThresholdBlk k' / 2)⌉₊)
    (max (9 * prev_end + 100) (max 2 k'))) (10 ^ 250 * (k' + 1) ^ 4) + 1
  have hK_exp : Real.exp 20000 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp 20000⌉₊ ≤ K by omega))
  have hlog : logThresholdBlk k' ≤ Real.log ((K ^ 2 : ℕ) : ℝ) := by
    have h1 : Real.exp (logThresholdBlk k' / 2) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp (logThresholdBlk k' / 2)⌉₊ ≤ K by omega))
    have h2 : logThresholdBlk k' / 2 ≤ Real.log (K : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
    have h3 : Real.log ((K ^ 2 : ℕ) : ℝ) = 2 * Real.log (K : ℝ) := by
      push_cast; rw [Real.log_pow]; norm_num
    linarith
  have hb := aBox_bounds hK_exp
  have ht : BlkThresholds K k' δ' 0 := blk_thresholds hδ' hK_exp hlog (by norm_num)
  have hqb := q_bounds hRH hK_exp ht.hkp_L
  have hbb := blk_basic_bounds hK_exp
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k' + 1 : ℕ) : ℝ)
  set M : ℝ := (MBlk K k' : ℝ)
  set D0 : ℕ := D0Blk K k'
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hL_pos : 0 < L := by linarith [hb.hlogN]
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k' + 1)
  have hB1_ge1 : (1 : ℝ) ≤ max 1 (0 : ℝ) := le_max_left 1 0
  have hk20_ge1 : (1 : ℝ) ≤ ((k' : ℝ) + 20) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k']
  have hgap : 9 * prev_end < ⌊(1 / 8 : ℝ) * N ^ ((4:ℝ)/5)⌋₊ := by
    have hprev : 9 * prev_end + 100 ≤ K := by omega
    have h2 : (((9 * prev_end).succ : ℕ) : ℝ) ≤ (1 / 8 : ℝ) * N ^ ((4:ℝ)/5) := by
      have hsucc : (((9 * prev_end).succ : ℕ) : ℝ) = 9 * (prev_end : ℝ) + 1 := by push_cast; ring
      rw [hsucc]
      have hp : (9 * prev_end + 100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hprev
      have hK8 : 8 * (K : ℝ) ≤ N ^ ((4:ℝ)/5) := by
        have hpow : (8 * (K : ℝ)) ^ (5 : ℕ) ≤ ((K ^ 2 : ℕ) : ℝ) ^ (4 : ℕ) := by
          push_cast; rw [mul_pow, ← pow_mul]
          have h8 : (8 : ℝ) ^ 5 ≤ (K : ℝ) ^ 3 := by
            have hK1 : (10000 : ℝ) ≤ (K : ℝ) := hb.hK_ge
            have hK2 : (10000 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hK1 2
            calc (8 : ℝ) ^ 5 = 32768 := by norm_num
              _ ≤ 10000 * 10000 ^ 2 := by norm_num
              _ ≤ (K : ℝ) * (K : ℝ) ^ 2 := mul_le_mul hK1 hK2 (by norm_num) (by linarith)
              _ = (K : ℝ) ^ 3 := by ring
          calc (8 : ℝ) ^ 5 * (K : ℝ) ^ 5 ≤ (K : ℝ) ^ 3 * (K : ℝ) ^ 5 :=
                mul_le_mul_of_nonneg_right h8 (by positivity)
            _ = (K : ℝ) ^ 8 := by ring
        have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast _ 4, ← Real.rpow_mul hN_pos.le] at hr
        norm_num at hr; exact hr
      linarith
    exact Nat.lt_of_succ_le (Nat.le_floor h2)
  have hprev_le : max 2 k ≤ 9 * K ^ 2 := by
    have h1 : max 2 k ≤ K := by omega
    have h2 : K ≤ K ^ 2 := by nlinarith [show 1 ≤ K by omega]
    omega
  have hN_tail : 10 ^ 500 * (k' + 1) ^ 8 ≤ K ^ 2 := by
    have h1 : 10 ^ 250 * (k' + 1) ^ 4 ≤ K := by omega
    have h2 : (10 ^ 250 * (k' + 1) ^ 4) ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : 10 ^ 500 * (k' + 1) ^ 8 = (10 ^ 250 * (k' + 1) ^ 4) ^ 2 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show 250 * 2 = 500 by norm_num, show 4 * 2 = 8 by norm_num]
    exact h3.trans_le h2
  obtain ⟨ω, hg⟩ := exists_good_omega hRH hK_exp ht
  have hcard_ω_N : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤
      3 * kp * N ^ ((1:ℝ)/50) / L :=
    hg.hcard_ω.trans ((mul_le_mul_of_nonneg_left ht.hM_le (by norm_num)).trans_eq (by ring))
  have hcard_ω_plain : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤
      3 * N ^ ((1:ℝ)/50) := by
    refine hcard_ω_N.trans ?_
    rw [show 3 * kp * N ^ ((1:ℝ)/50) / L = 3 * (kp / L) * N ^ ((1:ℝ)/50) by ring]
    have : kp / L ≤ 1 := (div_le_one hL_pos).mpr ht.hkp_L
    have hnn : 0 ≤ N ^ ((1:ℝ)/50) := Real.rpow_nonneg hN_pos.le _
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 3)) hnn
    linarith
  have hsum_q_plain : ∑ e : BlkIdx K, qBlk K k' e ≤ 3 * N ^ ((1:ℝ)/50) := by
    refine (hqb.hsum_all.trans (mul_le_mul_of_nonneg_left ht.hM_le (by norm_num))).trans ?_
    rw [show 3 * (kp * N ^ ((1:ℝ)/50) / L) = 3 * (kp / L) * N ^ ((1:ℝ)/50) by ring]
    have : kp / L ≤ 1 := (div_le_one hL_pos).mpr ht.hkp_L
    have hnn : 0 ≤ N ^ ((1:ℝ)/50) := Real.rpow_nonneg hN_pos.le _
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 3)) hnn
    linarith
  let h_sqf : ArithmeticFunction ℝ := hSqf (mBlk K) (sgnBlk K) ω
  let R_sel : Finset ℕ := blkR_sel K ω
  let L_sqf : ℂ → ℂ := blkL_sqf K ω
  let L_pow2 : ℂ → ℂ := blkL_pow2 K ω
  obtain ⟨hL_sqf_an, hpow2_p, hL_pow2_an, hL_sqf_real, hL_pow2_real, hL_sqf_err, h6_small, hδ0_adj_bd, _⟩ :=
    blk_L_sqf_pow2_delta0 hRH hK_exp ht hcard_ω_N hg.hgood3
  have hm_ge2 : ∀ e : BlkIdx K, 2 ≤ mBlk K e := fun e => by
    have : (2 : ℝ) ≤ (mBlk K e : ℝ) :=
      (by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (2:ℝ) ≤ N).trans (hbb.1 e).1
    exact_mod_cast this
  set δ0_adj : ℝ := (L_sqf 1).re + (L_pow2 1).re
  obtain ⟨p0_s, m_tail, L_adj, hp0_card, hp0_props, hm_props, hm0_ge, hm_double,
    hadj_one, hadj_zero, hadj_L1_sum, hadj_L1_bd, hadj_LS, hadj_exp1⟩ :=
    prime_and_comp_tail (k := k') (N := K ^ 2) (avoid := avoid) (δ0 := δ0_adj) hN_tail havoid' hδ0_adj_bd
  let h_adj : ArithmeticFunction ℝ := (p0_s.prod muAF) * hTail m_tail
  let h_pa : ArithmeticFunction ℝ := hPow2 R_sel * h_adj
  let h_blk : ArithmeticFunction ℝ := h_sqf * h_pa
  let L_blk : ℂ → ℂ := fun z => L_sqf z + L_pow2 z + Complex.log (Complex.exp (L_adj z))
  obtain ⟨hpa_one, hX0_ge1, hpa_zero, hsqf_zero, hsqf_one, hblk_one, hblk_zero, hpa_L1_sum, hpa_L1_bd, hblk_L1_sum, hblk_L1_one, hblk_LS⟩ :=
    blk_pa_and_LS_props hRH hK_exp ht hcard_ω_N hg.hgood3 hadj_one hadj_zero hadj_L1_sum hadj_L1_bd hadj_LS
  have hblk_L_box' := blk_L_box_bound hRH hK_exp ht hg.hgood4 hcard_ω_plain hsum_q_plain
    (fun z hz => (hL_sqf_an z hz).1)
    (fun z hz => ⟨(hL_pow2_an z hz).1, (hL_pow2_an z hz).2.2⟩)
    hL_sqf_err
    (fun s hs => ⟨(hadj_LS s hs).2.2.1, (hadj_LS s hs).2.2.2⟩)
  -- `hblk_floor_err` via `combine_sqf_pa_floor_err`
  set η_sqf : ℝ := 2 * (1 / 4 : ℝ) ^ D0 + 2 / Real.sqrt L + (8 / 9 : ℝ) * etaScaleBlk k' + 4 * N ^ (-(1:ℝ)/2)
  set η_pa : ℝ := (1 / 100 : ℝ) * (1 / 2 : ℝ) ^ (k' + 2)
  set η_blk : ℝ := η_sqf * (1 + η_pa) + 3 * η_pa
  have hη_sqf_le : η_sqf ≤ etaScaleBlk k' := by
    have he_eq : etaScaleBlk k' = (1 / 400 : ℝ) * (1 / 2 : ℝ) ^ (k' + 2) := by
      unfold etaScaleBlk; rw [one_div, mul_inv, one_div (2 : ℝ), inv_pow]; ring
    have he_inv : 1 / etaScaleBlk k' = 400 * (2 : ℝ) ^ (k' + 2) := by
      unfold etaScaleBlk; rw [one_div, one_div, inv_inv]
    have h1 : 2 * (1 / 4 : ℝ) ^ D0 ≤ (1 / 100 : ℝ) * etaScaleBlk k' := by
      rw [he_eq]
      have hD : k' + 2000 ≤ D0 := ht.hD0_ge_k
      have hpow : (1 / 4 : ℝ) ^ D0 = (1 / 2 : ℝ) ^ (2 * D0) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [hpow]
      have hsub : (1 / 2 : ℝ) ^ (2 * D0) ≤ (1 / 2 : ℝ) ^ (k' + 2 + 20) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [pow_add] at hsub
      have h20 : (1 / 2 : ℝ) ^ 20 ≤ 1 / 80000 := by norm_num
      have hu : 0 ≤ (1 / 2 : ℝ) ^ (k' + 2) := by positivity
      calc 2 * (1 / 2 : ℝ) ^ (2 * D0)
          ≤ 2 * ((1 / 2 : ℝ) ^ (k' + 2) * (1 / 2 : ℝ) ^ 20) := mul_le_mul_of_nonneg_left hsub (by norm_num)
        _ ≤ 2 * ((1 / 2 : ℝ) ^ (k' + 2) * (1 / 80000)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h20 hu) (by norm_num)
        _ ≤ (1 / 100 : ℝ) * ((1 / 400 : ℝ) * (1 / 2 : ℝ) ^ (k' + 2)) := by linarith
    have h2 : 2 / Real.sqrt L ≤ (1 / 100 : ℝ) * etaScaleBlk k' := by
      have hL_log : (10 : ℝ) ^ 50 * kp ^ 52 * (1 / etaScaleBlk k') ^ 4 ≤ L := by
        refine le_trans ?_ ht.hlog; unfold logThresholdBlk
        rw [show (1 / etaScaleBlk k') ^ 4 = 1 / (etaScaleBlk k') ^ 4 by rw [div_pow, one_pow], mul_one_div]
        refine div_le_div_of_nonneg_right ?_ (pow_nonneg (etaScaleBlk_pos k').le 4)
        have hu : 1 ≤ (uCutBlk k') ^ 4 := one_le_pow₀ (uCutBlk_ge1 k')
        have h1' : (10 : ℝ) ^ 50 * 1 ≤ (10 : ℝ) ^ 50 * (uCutBlk k') ^ 4 := mul_le_mul_of_nonneg_left hu (by norm_num)
        calc (10 : ℝ) ^ 50 * kp ^ 52 = (10 : ℝ) ^ 50 * 1 * kp ^ 52 := by ring
          _ ≤ (10 : ℝ) ^ 50 * (uCutBlk k') ^ 4 * kp ^ 52 :=
              mul_le_mul_of_nonneg_right h1' (pow_nonneg (by linarith) 52)
      have he1 : 1 ≤ 1 / etaScaleBlk k' := by
        rw [he_inv]; have : (1 : ℝ) ≤ (2 : ℝ) ^ (k' + 2) := one_le_pow₀ (by norm_num); linarith
      have hsq : (200 / etaScaleBlk k') ^ 2 ≤ L := by
        calc (200 / etaScaleBlk k') ^ 2 = (40000 * 1) * (1 / etaScaleBlk k') ^ 2 := by ring
          _ ≤ ((10 : ℝ) ^ 50 * kp ^ 52) * (1 / etaScaleBlk k') ^ 4 := by
              have h1' : (1 : ℝ) ≤ kp ^ 52 := one_le_pow₀ hkp1
              have h2' : (1 / etaScaleBlk k') ^ 2 ≤ (1 / etaScaleBlk k') ^ 4 := pow_le_pow_right₀ he1 (by norm_num)
              exact mul_le_mul (mul_le_mul (by norm_num) h1' zero_le_one (by norm_num)) h2'
                (by positivity) (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 52))
          _ ≤ L := hL_log
      have hsqrtL : 200 / etaScaleBlk k' ≤ Real.sqrt L :=
        (Real.sqrt_sq (by have := etaScaleBlk_pos k'; positivity)).symm.le.trans (Real.sqrt_le_sqrt hsq)
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hL_pos)]
      calc (2 : ℝ) = (1 / 100 : ℝ) * etaScaleBlk k' * (200 / etaScaleBlk k') := by
            have hne := (etaScaleBlk_pos k').ne'; field_simp; ring
        _ ≤ (1 / 100 : ℝ) * etaScaleBlk k' * Real.sqrt L :=
            mul_le_mul_of_nonneg_left hsqrtL (mul_nonneg (by norm_num) (etaScaleBlk_pos k').le)
    have h3 : 4 * N ^ (-(1:ℝ)/2) ≤ (1 / 100 : ℝ) * etaScaleBlk k' := by
      have hbig : 400 / etaScaleBlk k' ≤ N ^ ((1:ℝ)/2) := by
        rw [show 400 / etaScaleBlk k' = 400 * (1 / etaScaleBlk k') by ring, he_inv]
        have h2p : (2 : ℝ) ^ (k' + 2) ≤ (2 : ℝ) ^ (k' + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc 400 * (400 * (2 : ℝ) ^ (k' + 2))
            ≤ 10 ^ 50 * (2 : ℝ) ^ (k' + 8) * 1 * 1 := by
              rw [mul_one, mul_one]; rw [show 400 * (400 * (2 : ℝ) ^ (k' + 2)) = 160000 * (2 : ℝ) ^ (k' + 2) by ring]
              exact mul_le_mul (by norm_num) h2p (by positivity) (by positivity)
          _ ≤ 10 ^ 50 * (2 : ℝ) ^ (k' + 8) * max 1 (0 : ℝ) * ((k' : ℝ) + 20) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hB1_ge1 (by positivity)) hk20_ge1 zero_le_one (by positivity)
          _ ≤ N ^ ((1:ℝ)/2) := ht.hN_1000.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
      rw [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      calc (4 : ℝ) = (1 / 100 : ℝ) * etaScaleBlk k' * (400 / etaScaleBlk k') := by
            have hne := (etaScaleBlk_pos k').ne'; field_simp; ring
        _ ≤ (1 / 100 : ℝ) * etaScaleBlk k' * N ^ ((1:ℝ)/2) :=
            mul_le_mul_of_nonneg_left hbig (mul_nonneg (by norm_num) (etaScaleBlk_pos k').le)
    dsimp only [η_sqf]; linarith [etaScaleBlk_pos k']
  have hη_small : η_blk * max 1 B1_prev ≤ (1 / 2 : ℝ) ^ (k + 2) := by
    set u : ℝ := (1 / 2 : ℝ) ^ (k' + 2)
    have hu0 : 0 ≤ u := by positivity
    have hu1 : u ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have he_eq : etaScaleBlk k' = (1 / 400 : ℝ) * u := by
      unfold etaScaleBlk; dsimp only [u]; rw [one_div, mul_inv, one_div (2 : ℝ), inv_pow]; ring
    have hη_blk_le : η_blk ≤ u := by
      dsimp only [η_blk, η_pa]
      calc η_sqf * (1 + (1 / 100 : ℝ) * u) + 3 * ((1 / 100 : ℝ) * u)
          ≤ ((1 / 400 : ℝ) * u) * (1 + 1) + 3 * ((1 / 100 : ℝ) * u) := by
            have : η_sqf ≤ (1 / 400 : ℝ) * u := hη_sqf_le.trans_eq he_eq
            have hnn : 0 ≤ η_sqf := by dsimp only [η_sqf]; have := etaScaleBlk_pos k'; positivity
            gcongr; linarith
        _ = (7 / 200 : ℝ) * u := by ring
        _ ≤ u := by linarith
    have hcancel : u * (2 : ℝ) ^ s = (1 / 2 : ℝ) ^ (k + 2) := by
      dsimp only [u, k']
      rw [show k + s + 2 = (k + 2) + s by omega, pow_add, mul_assoc, ← mul_pow]; norm_num
    calc η_blk * max 1 B1_prev ≤ u * (2 : ℝ) ^ s := by
          have hnn : 0 ≤ η_blk := by dsimp only [η_blk, η_sqf, η_pa]; have := etaScaleBlk_pos k'; positivity
          exact mul_le_mul hη_blk_le hB1_pow (le_trans zero_le_one (le_max_left 1 _)) hu0
      _ = (1 / 2 : ℝ) ^ (k + 2) := hcancel
  have hsqf_err : ∀ z : ℝ, 1 ≤ z →
      |(∑ m ∈ Finset.Icc 1 ⌊z⌋₊, h_sqf m * (⌊z / (m : ℝ)⌋₊ : ℝ)) - z * (Complex.exp (L_sqf 1)).re -
          ((⌊z⌋₊ : ℝ) - z)| ≤ η_sqf * z ^ ((1:ℝ)/100) := fun z hz => by
    have hH_sqf_eq : (Complex.exp (L_sqf 1)).re = ∏ e : BlkIdx K, (1 + (if ω e then sgnBlk K e else 0) / (mBlk K e : ℝ)) := by
      have hLS := (LSeries_hSqf hm_ge2 (sgnBlk K) ω 1).2
      rw [(hL_sqf_an 1 (by norm_num)).2, hLS]
      have hpr : ∏ e : BlkIdx K, (1 + ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))) =
          ((∏ e : BlkIdx K, (1 + (if ω e then sgnBlk K e else 0) / (mBlk K e : ℝ)) : ℝ) : ℂ) := by
        push_cast; refine Finset.prod_congr rfl fun e _ => by rw [Complex.cpow_neg_one]; ring
      rw [hpr, Complex.ofReal_re]
    rw [hH_sqf_eq]
    exact blk_sqf_floor_err hRH hK_exp ht hg hz
  have hH_inv : (Complex.exp (L_sqf 1)).re * (LSeries (fun n => (h_pa n : ℂ)) 1).re = 1 := by
    have hLS_pa : LSeries (fun n => (h_pa n : ℂ)) 1 = Complex.exp (L_pow2 1 + L_adj 1) := by
      have h2 := hpow2_p.2.2.2.2.2 1 (by norm_num)
      have h3 := hadj_LS 1 (by norm_num)
      have hconv_pa : LSeries.convolution (fun n => (hPow2 R_sel n : ℂ)) (fun n => (h_adj n : ℂ)) =
          fun n => (h_pa n : ℂ) := by
        ext n; change _ = ((hPow2 R_sel * h_adj) n : ℂ)
        rw [ArithmeticFunction.mul_apply, LSeries.convolution_def]; push_cast; rfl
      rw [← hconv_pa, LSeries_convolution' h2.1 h3.1, ← (hL_pow2_an 1 (by norm_num)).2.1, h3.2.1, Complex.exp_add]
    have hprod1 : Complex.exp (L_sqf 1) * LSeries (fun n => (h_pa n : ℂ)) 1 = 1 := by
      rw [hLS_pa, ← Complex.exp_add]; dsimp only [L_sqf, L_pow2]; rw [hL_sqf_real, hL_pow2_real]
      have : ((L_sqf 1).re : ℂ) + (((L_pow2 1).re : ℂ) + L_adj 1) = L_adj 1 + (δ0_adj : ℂ) := by
        dsimp only [δ0_adj]; push_cast; ring
      rw [this, hadj_exp1]
    have hsqf_r : Complex.exp (L_sqf 1) = ((Complex.exp (L_sqf 1)).re : ℂ) := by
      dsimp only [L_sqf]; rw [hL_sqf_real, ← Complex.ofReal_exp, Complex.ofReal_re]
    have hpa_r : LSeries (fun n => (h_pa n : ℂ)) 1 = ((LSeries (fun n => (h_pa n : ℂ)) 1).re : ℂ) := by
      have heq : LSeries (fun n => (h_pa n : ℂ)) 1 = ((∑' d : ℕ, h_pa d / (d : ℝ) : ℝ) : ℂ) := by
        unfold LSeries
        have hterm : ∀ d : ℕ, LSeries.term (fun n => (h_pa n : ℂ)) 1 d = ((h_pa d / (d : ℝ) : ℝ) : ℂ) := fun d => by
          by_cases hd : d = 0
          · subst hd; simp [LSeries.term]
          · rw [LSeries.term_of_ne_zero hd, Complex.cpow_one]; push_cast; rfl
        simp_rw [hterm, Complex.ofReal_tsum]
      rw [heq, Complex.ofReal_re]
    rw [hsqf_r, hpa_r, ← Complex.ofReal_mul] at hprod1
    exact_mod_cast hprod1
  have hH_pa_eq : (LSeries (fun n => (h_pa n : ℂ)) 1).re = ∑' d : ℕ, h_pa d / (d : ℝ) := by
    have heq : LSeries (fun n => (h_pa n : ℂ)) 1 = ((∑' d : ℕ, h_pa d / (d : ℝ) : ℝ) : ℂ) := by
      unfold LSeries
      have hterm : ∀ d : ℕ, LSeries.term (fun n => (h_pa n : ℂ)) 1 d = ((h_pa d / (d : ℝ) : ℝ) : ℂ) := fun d => by
        by_cases hd : d = 0
        · subst hd; simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hd, Complex.cpow_one]; push_cast; rfl
      simp_rw [hterm, Complex.ofReal_tsum]
    rw [heq, Complex.ofReal_re]
  have hH_bd : |(Complex.exp (L_sqf 1)).re| ≤ 2 := by
    have h10 : (10 : ℝ) ≤ N ^ ((4:ℝ)/5) := ht.hconst_le_N 10 (4 / 5) (by norm_num) (by norm_num) (by norm_num)
    have hN45 : N ^ (-(4:ℝ)/5) ≤ 1 / 10 := by
      rw [show (-(4:ℝ)/5 : ℝ) = -((4:ℝ)/5) by ring, Real.rpow_neg hN_pos.le, one_div (10 : ℝ)]
      exact inv_anti₀ (by norm_num) h10
    have hLpow1 : |(L_pow2 1).re| ≤ (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) :=
      (Complex.abs_re_le_norm _).trans (by
        have hp := (hL_pow2_an 1 (by norm_num)).2.2
        simp only [Complex.one_re, show (1:ℝ)/50 - 2 * 1 = -(99:ℝ)/50 by norm_num] at hp
        exact hp.trans h6_small)
    have hLsqf_re : |(L_sqf 1).re| ≤ (3 / 5 : ℝ) * N ^ (-(4:ℝ)/5) := by
      have : (L_sqf 1).re = δ0_adj - (L_pow2 1).re := by dsimp only [δ0_adj]; ring
      rw [this]; linarith [abs_sub δ0_adj (L_pow2 1).re, hδ0_adj_bd, hLpow1]
    have hre : (L_sqf 1).re ≤ 1 / 2 := (le_abs_self _).trans (hLsqf_re.trans (by linarith))
    have hpos : (Complex.exp (L_sqf 1)).re = Real.exp (L_sqf 1).re := by
      conv_lhs => dsimp only [L_sqf]; rw [hL_sqf_real]
      rw [← Complex.ofReal_exp, Complex.ofReal_re]
    rw [hpos, abs_of_pos (Real.exp_pos _)]
    have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith only [Real.exp_pos (1 / 2 : ℝ), this, h3]
    exact (Real.exp_le_exp.mpr hre).trans he12
  have hpa_tail : ∑' n : ℕ, (if 2 ≤ n then |h_pa n| / (n : ℝ) ^ ((1:ℝ)/100) else 0) ≤ η_pa := by
    rw [tail_eq_tsum_sub_one hpa_one hpa_L1_sum]; linarith
  have hblk_floor_err : ∀ y : ℝ, 1 ≤ y →
      |(∑ m ∈ Finset.Icc 1 ⌊y⌋₊, h_blk m * (⌊y / (m : ℝ)⌋₊ : ℝ)) - (⌊y⌋₊ : ℝ)| ≤ η_blk * y ^ ((1:ℝ)/100) :=
    fun y hy => combine_sqf_pa_floor_err hH_inv hH_bd hH_pa_eq hpa_one hsqf_one hX0_ge1
      hpa_zero hsqf_zero hpa_L1_sum hpa_tail (by dsimp only [η_sqf]; have := etaScaleBlk_pos k'; positivity)
      (by dsimp only [η_pa]; positivity) hsqf_err hy
  -- `htv_sum`
  have htv_sum : ((k + 1 : ℕ) : ℝ) / 16 * (9 * N) ^ ((1:ℝ)/50) ≤
      ∑ p ∈ (Q1Set K).filter (fun p => ∃ p' : ↥(Q1Set K), p'.1 = p ∧ ω (Sum.inr p') = true),
        Real.log (p : ℝ) := by
    have hcard_eq : (((Q1Set K).filter (fun p => ∃ p' : ↥(Q1Set K), p'.1 = p ∧ ω (Sum.inr p') = true)).card : ℝ) =
        ∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0 := by
      have hset : (Q1Set K).filter (fun p => ∃ p' : ↥(Q1Set K), p'.1 = p ∧ ω (Sum.inr p') = true) =
          ((Finset.univ : Finset ↥(Q1Set K)).filter (fun p' => ω (Sum.inr p') = true)).image Subtype.val := by
        ext p; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro ⟨_, p', heq, hωp⟩; exact ⟨p', hωp, heq⟩
        · rintro ⟨p', hωp, rfl⟩; exact ⟨p'.2, p', rfl, hωp⟩
      rw [hset, Finset.card_image_of_injective _ Subtype.val_injective, ← Finset.sum_boole]
    have h9 : (9 : ℝ) ^ ((1:ℝ)/50) ≤ 2 := by
      have hp : (9 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
      have hr := Real.rpow_le_rpow (by norm_num) hp (by norm_num : (0 : ℝ) ≤ 1 / 50)
      rwa [← Real.rpow_natCast (2 : ℝ) 50, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((50 : ℕ) : ℝ) * (1 / 50) = 1 by norm_num, Real.rpow_one] at hr
    have hkk' : ((k + 1 : ℕ) : ℝ) ≤ kp := by dsimp only [kp, k']; exact_mod_cast (by omega : k + 1 ≤ k + s + 1)
    calc ((k + 1 : ℕ) : ℝ) / 16 * (9 * N) ^ ((1:ℝ)/50)
        ≤ kp / 16 * (9 * N) ^ ((1:ℝ)/50) := by gcongr
      _ = kp / 16 * ((9 : ℝ) ^ ((1:ℝ)/50) * N ^ ((1:ℝ)/50)) := by rw [Real.mul_rpow (by norm_num) hN_pos.le]
      _ ≤ kp / 16 * (2 * N ^ ((1:ℝ)/50)) := by gcongr
      _ = (kp * N ^ ((1:ℝ)/50) / (2 * L)) / 4 * L := by field_simp; ring
      _ ≤ (M / 4) * L := by gcongr; exact ht.hM_lo
      _ ≤ (∑ p : ↥(Q1Set K), if ω (Sum.inr p) then (1 : ℝ) else 0) * L :=
          mul_le_mul_of_nonneg_right hg.hgood1.le hL_pos.le
      _ = ∑ _p ∈ (Q1Set K).filter (fun p => ∃ p' : ↥(Q1Set K), p'.1 = p ∧ ω (Sum.inr p') = true), L := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
      _ ≤ _ := Finset.sum_le_sum fun p hp =>
          Real.log_le_log hN_pos (hb.hL1_ge_N.trans (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1))
  have hblk_assoc : h_sqf * hPow2 R_sel * h_adj = h_blk := mul_assoc h_sqf (hPow2 R_sel) h_adj
  have hpow_le : (1 / 2 : ℝ) ^ (k' + 2) ≤ (1 / 2 : ℝ) ^ (k + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hδ'_le : δ' ≤ 1 / ((k : ℝ) + 10) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by dsimp only [k']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) s])
  exact ⟨{
    K := K
    δ := 1 / ((k : ℝ) + 10)
    ω := ω
    p0_s := p0_s
    m_tail := m_tail
    L_blk := L_blk
    η_blk := η_blk
    hδ := rfl
    hK_exp := hK_exp
    hgap := hgap
    hprev_le := hprev_le
    hη_nn := by dsimp only [η_blk, η_sqf, η_pa]; have := etaScaleBlk_pos k'; positivity
    hη_small := hη_small
    hp0_card := hp0_card
    hp0_props := hp0_props
    hm_props := hm_props
    hm0_ge := hm0_ge
    hm_double := hm_double
    htv_sum := htv_sum
    hblk_one := by change (h_sqf * hPow2 R_sel * h_adj) 1 = 1; rw [hblk_assoc]; exact hblk_one
    hblk_zero := fun n hn hlt => by change (h_sqf * hPow2 R_sel * h_adj) n = 0; rw [hblk_assoc]; exact hblk_zero n hn hlt
    hblk_L1_sum := by change Summable (fun n : ℕ => |(h_sqf * hPow2 R_sel * h_adj) n| / (n : ℝ) ^ ((1:ℝ)/100)); rw [hblk_assoc]; exact hblk_L1_sum
    hblk_L1_one := by
      change ∑' n : ℕ, |(h_sqf * hPow2 R_sel * h_adj) n| / (n : ℝ) ≤ _
      rw [hblk_assoc]
      have h1' : ∑' n : ℕ, |h_blk n| / (n : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ (k' + 2) := by
        simpa only [Real.rpow_one] using hblk_L1_one
      exact h1'.trans (by linarith)
    hblk_floor_err := fun y hy => by
      change |(∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (h_sqf * hPow2 R_sel * h_adj) m * (⌊y / (m : ℝ)⌋₊ : ℝ)) - (⌊y⌋₊ : ℝ)| ≤ _
      rw [hblk_assoc]; exact hblk_floor_err y hy
    hblk_LS := fun s hs => by
      change LSeriesSummable (fun n => ((h_sqf * hPow2 R_sel * h_adj) n : ℂ)) s ∧
        LSeries (fun n => ((h_sqf * hPow2 R_sel * h_adj) n : ℂ)) s = Complex.exp (L_blk s) ∧
        AnalyticAt ℂ (fun z => Complex.exp (L_blk z)) s
      rw [hblk_assoc]; exact hblk_LS s hs
    hblk_L_box := fun z hz1 hz2 hz3 =>
      let ⟨ha, hb'⟩ := hblk_L_box' z (by linarith)
        (by linarith [show (k : ℝ) ≤ (k' : ℝ) by exact_mod_cast (by omega : k ≤ k')])
        (by linarith [show (k : ℝ) ≤ (k' : ℝ) by exact_mod_cast (by omega : k ≤ k')])
      ⟨ha, hb'.trans hpow_le⟩
  }⟩

end BH04
end