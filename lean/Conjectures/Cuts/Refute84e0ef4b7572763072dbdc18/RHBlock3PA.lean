import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock3A
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron2
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.ZetaMoment3

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

lemma perron_key_bound {K k r : ℕ} {z : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ))
    (hk_big : 10 ^ 100 * ((k + 1 : ℕ) : ℝ) ^ 52 ≤ (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 3)
    (hr : 1 ≤ r) (hz_pos : 0 < z)
    (hlg : z ^ ((1:ℝ)/100) <
      (3 * Real.exp 1 * ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) /
        ((r : ℝ) * Real.sqrt (Real.log ((K ^ 2 : ℕ) : ℝ)))) ^ r) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    let L : ℝ := Real.log N
    let δ0 : ℝ := 1 / L
    let E_in : ℝ := (10 ^ 31 * ((k + 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 * L ^ 19 / N ^ ((49:ℝ)/50)) ^ r
    z ^ ((49:ℝ)/100 + δ0) * E_in ≤ 10 ^ (-(18 : ℤ)) * (r : ℝ) ^ (-(2 : ℝ)) * L ^ (-(5:ℝ)/2 * (r : ℝ)) ∧
    Real.log (2 + z ^ ((99:ℝ)/100)) ≤ 4 * (r : ℝ) * L ∧
    Real.log (2 + z ^ 2) ≤ 7 * (r : ℝ) * L ∧
    ((k + 1 : ℕ) : ℝ) ≤ L := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set δ0 : ℝ := 1 / L
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < r := by linarith
  have hδ0 : 0 < δ0 := by dsimp only [δ0]; positivity
  have hδ_sm : 100 * δ0 ≤ 1 := by dsimp only [δ0]; rw [mul_one_div, div_le_one hL_pos]; linarith
  have hkp_L : kp ≤ L := by
    by_contra hgt; push Not at hgt
    have h1 : L ^ 3 < kp ^ 3 := pow_lt_pow_left₀ hgt hL_pos.le (by norm_num)
    have h2 : kp ^ 3 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    have h3 : kp ^ 52 ≤ 10 ^ 100 * kp ^ 52 := le_mul_of_one_le_left (by positivity) (by norm_num)
    linarith
  have hN_δ0 : N ^ δ0 = Real.exp 1 := by
    dsimp only [δ0, L]; rw [Real.rpow_def_of_pos hb.hN_pos, mul_one_div_cancel hL_pos.ne']
  set M_cut : ℝ := 3 * Real.exp 1 * kp * N ^ ((1:ℝ)/50) / ((r : ℝ) * Real.sqrt L)
  have hM_cut_pos : 0 < M_cut :=
    div_pos (mul_pos (mul_pos (by linarith [Real.exp_pos 1]) (by linarith)) (Real.rpow_pos_of_pos hb.hN_pos _))
      (mul_pos hr_pos (Real.sqrt_pos.mpr hL_pos))
  have hkey : z ^ ((49:ℝ)/100 + δ0) *
      (10 ^ 31 * kp * (r : ℝ) ^ 2 * L ^ 19 / N ^ ((49:ℝ)/50)) ^ r ≤
      10 ^ (-(18 : ℤ)) * (r : ℝ) ^ (-(2 : ℝ)) * L ^ (-(5:ℝ)/2 * (r : ℝ)) := by
    set e_p : ℝ := 49 + 100 * δ0
    have hep_pos : 0 < e_p := by dsimp only [e_p]; linarith
    have hep_le50 : e_p ≤ 50 := by dsimp only [e_p]; linarith
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hz_pos.le _) hlg.le hep_pos.le
    rw [← Real.rpow_mul hz_pos.le, show (1:ℝ)/100 * e_p = (49:ℝ)/100 + δ0 by dsimp only [e_p]; ring,
      ← Real.rpow_natCast M_cut r, ← Real.rpow_mul hM_cut_pos.le] at h1
    have hM_exp : M_cut ^ ((r : ℝ) * e_p) =
        (3 * Real.exp 1 * kp) ^ ((r : ℝ) * e_p) *
        (r : ℝ) ^ (-((r : ℝ) * e_p)) *
        (Real.sqrt L) ^ (-((r : ℝ) * e_p)) *
        N ^ ((49:ℝ)/50 * (r : ℝ) + 2 * δ0 * (r : ℝ)) := by
      dsimp only [M_cut]
      have h3e_nn : 0 ≤ 3 * Real.exp 1 * kp := by positivity
      have hNp_nn : 0 ≤ N ^ ((1:ℝ)/50) := Real.rpow_nonneg hb.hN_pos.le _
      rw [Real.div_rpow (mul_nonneg h3e_nn hNp_nn) (mul_nonneg hr_pos.le (Real.sqrt_nonneg L)),
        Real.mul_rpow h3e_nn hNp_nn,
        Real.mul_rpow hr_pos.le (Real.sqrt_nonneg L),
        ← Real.rpow_mul hb.hN_pos.le,
        show (1:ℝ)/50 * ((r : ℝ) * e_p) = (49:ℝ)/50 * (r : ℝ) + 2 * δ0 * (r : ℝ) by dsimp only [e_p]; ring,
        div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg hr_pos.le, ← Real.rpow_neg (Real.sqrt_nonneg L)]
      ring
    have h3e_le : 3 * Real.exp 1 ≤ 9 := by linarith [Real.exp_one_lt_d9]
    have hkp_bd : (3 * Real.exp 1 * kp) ^ ((r : ℝ) * e_p) ≤ ((9 * kp) ^ 50) ^ r := by
      have h3e_nn : 0 ≤ 3 * Real.exp 1 * kp := mul_nonneg (by linarith [Real.exp_pos 1]) (by linarith)
      have h1' : (3 * Real.exp 1 * kp) ^ ((r : ℝ) * e_p) ≤ (9 * kp) ^ ((r : ℝ) * 50) :=
        (Real.rpow_le_rpow h3e_nn (mul_le_mul_of_nonneg_right h3e_le (by linarith)) (mul_nonneg hr_pos.le hep_pos.le)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (mul_le_mul_of_nonneg_left hep_le50 hr_pos.le))
      exact h1'.trans_eq (by rw [show (r : ℝ) * 50 = ((50 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, pow_mul])
    have hr_bd : (r : ℝ) ^ (-((r : ℝ) * e_p)) * ((r : ℝ) ^ 2) ^ r ≤ (r : ℝ) ^ (-(2 : ℝ)) := by
      rw [← pow_mul, ← Real.rpow_natCast (r : ℝ) (2 * r), ← Real.rpow_add hr_pos]
      have hre : 49 * (r : ℝ) ≤ (r : ℝ) * e_p := by
        have he49 : (49 : ℝ) ≤ e_p := by dsimp only [e_p]; linarith only [hδ0]
        linarith only [mul_le_mul_of_nonneg_left he49 hr_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by push_cast; linarith only [hre, hr1])
    have hL_bd : (Real.sqrt L) ^ (-((r : ℝ) * e_p)) * (L ^ 19) ^ r ≤ (L ^ (-(11:ℝ)/2)) ^ r := by
      have hsq : (Real.sqrt L) ^ (-((r : ℝ) * e_p)) ≤ L ^ (-(49:ℝ)/2 * (r : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]
        have hre : 49 * (r : ℝ) ≤ (r : ℝ) * e_p := by
          have he49 : (49 : ℝ) ≤ e_p := by dsimp only [e_p]; linarith only [hδ0]
          linarith only [mul_le_mul_of_nonneg_left he49 hr_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith only [hre])
      rw [← pow_mul, ← Real.rpow_natCast L (19 * r), ← Real.rpow_natCast (L ^ _) r, ← Real.rpow_mul hL_pos.le]
      calc _ ≤ L ^ (-(49:ℝ)/2 * (r : ℝ)) * L ^ ((19 * r : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hL_pos.le _)
        _ = L ^ (-(11:ℝ)/2 * (r : ℝ)) := by rw [← Real.rpow_add hL_pos]; congr 1; push_cast; ring
    have hN_bd : N ^ ((49:ℝ)/50 * (r : ℝ) + 2 * δ0 * (r : ℝ)) * (N ^ ((49:ℝ)/50))⁻¹ ^ r = (Real.exp 2) ^ r := by
      rw [inv_pow, ← Real.rpow_natCast (N ^ _) r, ← Real.rpow_mul hb.hN_pos.le, ← Real.rpow_neg hb.hN_pos.le,
        ← Real.rpow_add hb.hN_pos, show (49:ℝ)/50 * (r : ℝ) + 2 * δ0 * (r : ℝ) + -((49:ℝ)/50 * (r : ℝ)) = δ0 * ((2 * r : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul hb.hN_pos.le, hN_δ0, Real.rpow_natCast, pow_mul, ← Real.exp_nat_mul]; norm_num
    set C31 : ℝ := (10 : ℝ) ^ 31
    have hE_rew : (C31 * kp * (r : ℝ) ^ 2 * L ^ 19 / N ^ ((49:ℝ)/50)) ^ r =
        (C31 * kp) ^ r * ((r : ℝ) ^ 2) ^ r * (L ^ 19) ^ r * (N ^ ((49:ℝ)/50))⁻¹ ^ r := by
      rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow]
    have hconst_bd : (9 * kp) ^ 50 * (C31 * kp) * Real.exp 2 / L ^ 3 ≤ 10 ^ (-(18 : ℤ)) := by
      have h950 : (9 : ℝ) ^ 50 ≤ (10 : ℝ) ^ 50 := pow_le_pow_left₀ (by norm_num) (by norm_num) 50
      have he2 : Real.exp 2 ≤ 10 := by
        calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 2
          _ ≤ 10 := by norm_num
      have hnum : (9 * kp) ^ 50 * (C31 * kp) * Real.exp 2 ≤ (10 : ℝ) ^ 82 * kp ^ 52 := by
        rw [mul_pow]
        have h10 : (10 : ℝ) ^ 50 * C31 * 10 = (10 : ℝ) ^ 82 := by dsimp only [C31]; ring
        have hkp51 : kp ^ 50 * kp = kp ^ 51 := by ring
        calc (9 : ℝ) ^ 50 * kp ^ 50 * (C31 * kp) * Real.exp 2
            ≤ (10 : ℝ) ^ 50 * kp ^ 50 * (C31 * kp) * 10 := by gcongr
          _ = ((10 : ℝ) ^ 50 * C31 * 10) * (kp ^ 50 * kp) := by ring
          _ = (10 : ℝ) ^ 82 * kp ^ 51 := by rw [h10, hkp51]
          _ ≤ (10 : ℝ) ^ 82 * kp ^ 52 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hkp1 (by norm_num)) (by positivity)
      rw [div_le_iff₀ (pow_pos hL_pos 3)]
      have hz18 : (10 : ℝ) ^ (-(18 : ℤ)) * (10 : ℝ) ^ 100 = (10 : ℝ) ^ 82 := by
        rw [← zpow_natCast (10 : ℝ) 100, ← zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0)]; norm_num
      calc (9 * kp) ^ 50 * (C31 * kp) * Real.exp 2 ≤ (10 : ℝ) ^ 82 * kp ^ 52 := hnum
        _ = (10 : ℝ) ^ (-(18 : ℤ)) * ((10 : ℝ) ^ 100 * kp ^ 52) := by rw [← mul_assoc, hz18]
        _ ≤ (10 : ℝ) ^ (-(18 : ℤ)) * L ^ 3 := mul_le_mul_of_nonneg_left hk_big (by positivity)
    have hE_nn : 0 ≤ (C31 * kp * (r : ℝ) ^ 2 * L ^ 19 / N ^ ((49:ℝ)/50)) ^ r :=
      pow_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg hb.hN_pos.le _)) r
    calc z ^ ((49:ℝ)/100 + δ0) * (C31 * kp * (r : ℝ) ^ 2 * L ^ 19 / N ^ ((49:ℝ)/50)) ^ r
        ≤ M_cut ^ ((r : ℝ) * e_p) * (C31 * kp * (r : ℝ) ^ 2 * L ^ 19 / N ^ ((49:ℝ)/50)) ^ r :=
          mul_le_mul_of_nonneg_right h1 hE_nn
      _ = ((3 * Real.exp 1 * kp) ^ ((r : ℝ) * e_p) * (C31 * kp) ^ r) *
          ((r : ℝ) ^ (-((r : ℝ) * e_p)) * ((r : ℝ) ^ 2) ^ r) *
          ((Real.sqrt L) ^ (-((r : ℝ) * e_p)) * (L ^ 19) ^ r) *
          (N ^ ((49:ℝ)/50 * (r : ℝ) + 2 * δ0 * (r : ℝ)) * (N ^ ((49:ℝ)/50))⁻¹ ^ r) := by
          rw [hM_exp, hE_rew]; ring
      _ ≤ (((9 * kp) ^ 50) ^ r * (C31 * kp) ^ r) *
          (r : ℝ) ^ (-(2 : ℝ)) * (L ^ (-(11:ℝ)/2)) ^ r * (Real.exp 2) ^ r := by
          rw [hN_bd]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hkp_bd (by positivity)) hr_bd
              (mul_nonneg (Real.rpow_nonneg hr_pos.le _) (by positivity)) (by positivity))
              hL_bd (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (by positivity)) (by positivity))
            (by positivity)
      _ = ((9 * kp) ^ 50 * (C31 * kp) * Real.exp 2 / L ^ 3) ^ r *
          (r : ℝ) ^ (-(2 : ℝ)) * L ^ (-(5:ℝ)/2 * (r : ℝ)) := by
          have hLsp : (L ^ (-(11:ℝ)/2)) ^ r = (L ^ 3)⁻¹ ^ r * L ^ (-(5:ℝ)/2 * (r : ℝ)) := by
            rw [inv_pow, ← Real.rpow_natCast (L ^ _) r, ← Real.rpow_mul hL_pos.le,
              ← pow_mul, ← Real.rpow_natCast L (3 * r), ← Real.rpow_neg hL_pos.le, ← Real.rpow_add hL_pos]
            congr 1; push_cast; ring
          rw [hLsp, div_eq_mul_inv, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ ((10 : ℝ) ^ (-(18 : ℤ))) ^ r * (r : ℝ) ^ (-(2 : ℝ)) * L ^ (-(5:ℝ)/2 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (div_nonneg (by positivity) (pow_nonneg hL_pos.le 3)) hconst_bd r)
            (Real.rpow_nonneg hr_pos.le _)) (Real.rpow_nonneg hL_pos.le _)
      _ ≤ (10 : ℝ) ^ (-(18 : ℤ)) * (r : ℝ) ^ (-(2 : ℝ)) * L ^ (-(5:ℝ)/2 * (r : ℝ)) := by
          have h10_le1 : (10 : ℝ) ^ (-(18 : ℤ)) ≤ 1 := by norm_num
          have hp : ((10 : ℝ) ^ (-(18 : ℤ))) ^ r ≤ (10 : ℝ) ^ (-(18 : ℤ)) :=
            (pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (-(18 : ℤ))) h10_le1 hr).trans_eq (pow_one _)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hr_pos.le _))
            (Real.rpow_nonneg hL_pos.le _)
  have hz_log : Real.log z ≤ 3 * (r : ℝ) * L := by
    have hz_le : z ≤ (9 * kp) ^ (100 * r) * N ^ (2 * r) := by
      have h1 : z ^ ((1:ℝ)/100) ≤ (9 * kp * N ^ ((1:ℝ)/50)) ^ r := hlg.le.trans (pow_le_pow_left₀ (by positivity) (by
        have hden : 1 ≤ (r : ℝ) * Real.sqrt L := one_le_mul_of_one_le_of_one_le hr1 (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hL_ge1)
        have h3e : 3 * Real.exp 1 ≤ 9 := by linarith [Real.exp_one_lt_d9]
        exact (div_le_self (by positivity) hden).trans (by gcongr)) r)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 100)
      rw [← Real.rpow_mul hz_pos.le, show (1:ℝ)/100 * 100 = 1 by norm_num, Real.rpow_one,
        ← Real.rpow_natCast _ r, ← Real.rpow_mul (by positivity),
        show (r : ℝ) * 100 = ((100 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow,
        ← Real.rpow_natCast (N ^ ((1:ℝ)/50)) (100 * r), ← Real.rpow_mul hb.hN_pos.le,
        show (1:ℝ)/50 * ((100 * r : ℕ) : ℝ) = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h2
      exact h2
    have hlog9kp : 100 * Real.log (9 * kp) ≤ L := by
      have h1 : 9 * kp ≤ L ^ 3 := by
        have hkp52 : kp ≤ kp ^ 52 := le_self_pow₀ hkp1 (by norm_num)
        linarith
      have h2 : Real.log (9 * kp) ≤ 3 * Real.log L := by
        have := Real.log_le_log (by positivity) h1; rwa [Real.log_pow, Nat.cast_ofNat] at this
      have h3 : Real.log L ≤ 4 * L ^ ((1:ℝ)/4) := by
        have := log_pow_le_rpow hL_ge1 (k := 1) (by norm_num) (α := 1 / 4) (by norm_num)
        simpa using this
      have h4 : (1200 : ℝ) ≤ L ^ ((3:ℝ)/4) := by
        have hp : (1200 : ℝ) ^ (4 : ℕ) ≤ L ^ (3 : ℕ) := by
          have : (1200 : ℝ) ^ 4 ≤ (40000 : ℝ) ^ 3 := by norm_num
          exact this.trans (pow_le_pow_left₀ (by norm_num) hL_ge 3)
        have hpow := Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast _ 3, ← Real.rpow_mul hL_pos.le] at hpow
        norm_num at hpow; exact hpow
      calc 100 * Real.log (9 * kp) ≤ 300 * Real.log L := by linarith
        _ ≤ 1200 * L ^ ((1:ℝ)/4) := by linarith
        _ ≤ L ^ ((3:ℝ)/4) * L ^ ((1:ℝ)/4) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have hlog_z := Real.log_le_log hz_pos hz_le
    rw [Real.log_mul (pow_ne_zero _ (by linarith)) (pow_ne_zero _ hb.hN_pos.ne'), Real.log_pow, Real.log_pow] at hlog_z
    push_cast at hlog_z
    have hlogN_eq : Real.log ((K : ℝ) ^ 2) = L := by dsimp only [L, N]; push_cast; rfl
    rw [hlogN_eq] at hlog_z
    have hmul : (r : ℝ) * (100 * Real.log (9 * kp)) ≤ (r : ℝ) * L := mul_le_mul_of_nonneg_left hlog9kp hr_pos.le
    linarith only [hlog_z, hmul]
  have hrL3 : 3 ≤ (r : ℝ) * L := by
    have : L ≤ (r : ℝ) * L := le_mul_of_one_le_left hL_pos.le hr1
    linarith only [hL_ge, this]
  have hz_log99 : Real.log (2 + z ^ ((99:ℝ)/100)) ≤ 4 * (r : ℝ) * L := by
    by_cases h1 : z ≤ 1
    · have hlt : 2 + z ^ ((99:ℝ)/100) ≤ 3 := by linarith [Real.rpow_le_one hz_pos.le h1 (by norm_num : (0:ℝ) ≤ 99/100)]
      have hl3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
      exact (Real.log_le_log (by linarith [Real.rpow_nonneg hz_pos.le ((99:ℝ)/100)]) hlt).trans (by linarith only [hl3, hrL3])
    · push Not at h1
      have hle : 2 + z ^ ((99:ℝ)/100) ≤ 3 * z := by
        have h := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (99:ℝ)/100 ≤ 1)
        rw [Real.rpow_one] at h; linarith only [h, h1]
      have hl := Real.log_le_log (by linarith [Real.rpow_nonneg hz_pos.le ((99:ℝ)/100)]) hle
      rw [Real.log_mul (by norm_num) hz_pos.ne'] at hl
      have hl3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith only [hl, hl3, hz_log, hrL3]
  have hz_log2 : Real.log (2 + z ^ 2) ≤ 7 * (r : ℝ) * L := by
    by_cases h1 : z ≤ 1
    · have hlt : 2 + z ^ 2 ≤ 3 := by nlinarith only [hz_pos, h1]
      have hl3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
      exact (Real.log_le_log (by nlinarith only [sq_nonneg z]) hlt).trans (by linarith only [hl3, hrL3])
    · push Not at h1
      have hle : 2 + z ^ 2 ≤ 3 * z ^ 2 := by nlinarith only [h1]
      have hl := Real.log_le_log (by nlinarith only [sq_nonneg z]) hle
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hz_pos.ne'), Real.log_pow, Nat.cast_ofNat] at hl
      have hl3 : Real.log 3 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith only [hl, hl3, hz_log, hrL3]
  exact ⟨hkey, hz_log99, hz_log2, hkp_L⟩

set_option maxHeartbeats 1200000 in
lemma R_EJ_blk_partA (hRH : RiemannHypothesis) {K k : ℕ} {z : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ))
    (hk_big : 10 ^ 100 * ((k + 1 : ℕ) : ℝ) ^ 52 ≤ (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 3)
    {J : Finset (BlkIdx K)} (hJ : J.card ≤ D0Blk K k) {r : ℕ} (hr : 1 ≤ r)
    (hsm : ((K ^ 2 : ℕ) : ℝ) ^ r ≤ z)
    (hlg : z ^ ((1:ℝ)/100) <
      (3 * Real.exp 1 * ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) /
        ((r : ℝ) * Real.sqrt (Real.log ((K ^ 2 : ℕ) : ℝ)))) ^ r) :
    |(∑ I ∈ (Finset.univ \ J).powersetCard r,
        (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
          ∑ j ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (2 * z ^ (-(99:ℝ)/100))⌋₊,
            step2 (z ^ (-(99:ℝ)/100)) (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (j : ℝ))) -
      z * elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r| ≤
      (1 / 2 : ℝ) * z ^ ((1:ℝ)/100) * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ (-(1:ℝ)/2 * (r : ℝ)) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set δ0 : ℝ := 1 / L
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hδ0 : 0 < δ0 := by dsimp only [δ0]; positivity
  have hδ1 : δ0 ≤ 1 / 4 := by dsimp only [δ0]; rw [div_le_iff₀ hL_pos]; linarith
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hz_pos : 0 < z := lt_of_lt_of_le (pow_pos hb.hN_pos r) hsm
  have hz_ge_N : N ≤ z := (show N = N ^ (1 : ℕ) by simp).trans_le ((pow_le_pow_right₀ hb.hN_ge1 hr).trans hsm)
  have hz_ge1 : 1 ≤ z := hb.hN_ge1.trans hz_ge_N
  obtain ⟨hperron_key, hlog_Δinv, hlog_z2, hkp_L⟩ := perron_key_bound hK hk_big hr hz_pos hlg
  have hqb := q_bounds hRH hK hkp_L
  have hbb := blk_basic_bounds hK
  have hes := elemSym_blk_bounds hRH hK hkp_L hJ hr
  set Δ0 : ℝ := z ^ (-(99:ℝ)/100)
  have hΔ0 : 0 < Δ0 := by positivity
  have hΔ0_inv : Δ0⁻¹ = z ^ ((99:ℝ)/100) := by
    dsimp only [Δ0]; rw [show -(99:ℝ)/100 = -((99:ℝ)/100) by ring, Real.rpow_neg hz_pos.le, inv_inv]
  have hΔ1 : Δ0 ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ z ^ ((99:ℝ)/100) := by
      have := Real.rpow_le_rpow (Real.exp_pos _).le (hb.hN_exp.trans hz_ge_N) (by norm_num : (0:ℝ) ≤ 99/100)
      rw [← Real.exp_mul] at this
      exact (by linarith [Real.add_one_le_exp (39600 : ℝ)] : (4:ℝ) ≤ Real.exp (40000 * (99/100))).trans this
    rw [show Δ0 = (Δ0⁻¹)⁻¹ from (inv_inv Δ0).symm, hΔ0_inv, one_div]; exact inv_anti₀ (by norm_num) h1
  have hb1_crit : ∀ t : ℝ, ‖B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 6 / (1 + Δ0 * |t|) := fun t => by
    have hσ : Δ0 * |1 / 2 + δ0| ≤ 1 := by
      rw [abs_of_pos (by linarith)]
      calc Δ0 * (1 / 2 + δ0) ≤ (1 / 4 : ℝ) * (3 / 4) := mul_le_mul hΔ1 (by linarith) (by linarith) (by norm_num)
        _ ≤ 1 := by norm_num
    exact norm_B1_div_bound hΔ0 hσ
  have hlin_crit : Continuous (fun t : ℝ => ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hζ_crit : Continuous (fun t : ℝ => riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_riemannZeta (fun h => by have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
        hlin_crit.continuousAt
  obtain ⟨C_ζ, _, hζ_bd⟩ := norm_zeta_line_le hRH hδ0 hδ1
  have hprod_pos : ∀ I : Finset (BlkIdx K), (0 : ℝ) < (I.prod (mBlk K) : ℕ) := fun I => by
    exact_mod_cast Finset.prod_pos fun e _ => by
      have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
  have hcpow_split : ∀ (I : Finset (BlkIdx K)) (s : ℂ),
      ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ s = (z : ℂ) ^ s * ∏ e ∈ I, (mBlk K e : ℂ) ^ (-s) := fun I s => by
    have hIp := hprod_pos I
    have hIp_eq : ∀ I' : Finset (BlkIdx K), ∏ e ∈ I', (mBlk K e : ℂ) ^ (-s) = (((I'.prod (mBlk K) : ℕ) : ℝ) : ℂ) ^ (-s) := fun I' => by
      induction I' using Finset.induction_on with
      | empty => simp
      | @insert e T he ih =>
        rw [Finset.prod_insert he, Finset.prod_insert he, ih, Nat.cast_mul, Complex.ofReal_mul]
        have heq1 : (mBlk K e : ℂ) = ((mBlk K e : ℝ) : ℂ) := by norm_cast
        have hT : ∏ x ∈ T, mBlk K x = T.prod (mBlk K) := rfl
        rw [hT, heq1]; exact (Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s)).symm
    rw [hIp_eq I, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hz_pos.le hIp.le, Complex.cpow_neg, div_eq_mul_inv]
  set E_in : ℝ := (10 ^ 31 * kp * (r : ℝ) ^ 2 * L ^ 19 / N ^ ((49:ℝ)/50)) ^ r
  set S_step : ℝ := ∑ I ∈ (Finset.univ \ J).powersetCard r,
    (∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
      ∑ j ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (2 * Δ0)⌋₊,
        step2 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (j : ℝ))
  let g_st : ℂ → ℂ := fun s => (B1 Δ0 s) ^ 2 * riemannZeta s * (z : ℂ) ^ s / s
  have hst_eq : (S_step : ℂ) - (z : ℂ) * elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r 1 =
      ((B1 Δ0 1) ^ 2 - 1) * (z : ℂ) * elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r 1 +
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    have hint_I : ∀ I ∈ (Finset.univ \ J).powersetCard r, Integrable (fun t : ℝ =>
        ((∏ e ∈ I, (qBlk K k e * sgnBlk K e) : ℝ) : ℂ) *
          (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
          riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := fun I _ => by
      have hIp := hprod_pos I
      have hB : Continuous (fun t : ℝ => (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2) :=
        Continuous.pow (continuous_iff_continuousAt.mpr fun t =>
          (B1_analyticAt hΔ0 _).continuousAt.comp hlin_crit.continuousAt) 2
      have hcont : Continuous (fun t : ℝ =>
          ((∏ e ∈ I, (qBlk K k e * sgnBlk K e) : ℝ) : ℂ) *
            (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
            riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
        ((((continuous_const.mul hB).mul hζ_crit).mul
          (hlin_crit.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hz_pos hIp).ne')))).div hlin_crit
          fun t h0 => by have := congrArg Complex.re h0; simp at this; linarith)
      refine ((step2_kernel_decay hΔ0 hΔ1 hδ0 hδ1).1.const_mul
        (|∏ e ∈ I, (qBlk K k e * sgnBlk K e)| * 108 * C_ζ * (z / ((I.prod (mBlk K) : ℕ) : ℝ)) ^ (1 / 2 + δ0))).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hpow2 : ‖B1 Δ0 s‖ ^ 2 ≤ 36 / (1 + Δ0 * |t|) ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (hb1_crit t) 2).trans_eq (by rw [div_pow]; norm_num)
      have hsinv : 1 / ‖s‖ ≤ 3 / (1 + |t|) := by
        have hr' : 1 / 2 ≤ ‖s‖ := by
          have h := Complex.abs_re_le_norm s
          rw [show s.re = 1 / 2 + δ0 by dsimp only [s]; simp, abs_of_pos (by linarith)] at h; linarith
        have hi : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
        rw [div_le_div_iff₀ (by linarith) (by linarith [abs_nonneg t])]; linarith
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hz_pos hIp), show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
      calc _ = |∏ e ∈ I, (qBlk K k e * sgnBlk K e)| * ‖B1 Δ0 s‖ ^ 2 * ‖riemannZeta s‖ *
              (z / ((I.prod (mBlk K) : ℕ) : ℝ)) ^ (1 / 2 + δ0) * (1 / ‖s‖) := by ring
        _ ≤ |∏ e ∈ I, (qBlk K k e * sgnBlk K e)| * (36 / (1 + Δ0 * |t|) ^ 2) * (C_ζ * (1 + |t|) ^ δ0) *
              (z / ((I.prod (mBlk K) : ℕ) : ℝ)) ^ (1 / 2 + δ0) * (3 / (1 + |t|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _)) (hζ_bd t) (norm_nonneg _) (by positivity))
              (by positivity)) hsinv (by positivity) (by positivity)
        _ = _ := by field_simp [(show 1 + Δ0 * |t| ≠ 0 by positivity), (show 1 + |t| ≠ 0 by linarith [abs_nonneg t])]; ring
    dsimp only [S_step]; rw [Complex.ofReal_sum]
    have hterm_eq : ∀ I ∈ (Finset.univ \ J).powersetCard r,
        (((∏ e ∈ I, (qBlk K k e * sgnBlk K e)) *
            ∑ j ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (2 * Δ0)⌋₊,
              step2 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (j : ℝ)) : ℝ) : ℂ) =
        (B1 Δ0 1) ^ 2 * (z : ℂ) * (∏ e ∈ I, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))) +
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
          ((∏ e ∈ I, (qBlk K k e * sgnBlk K e) : ℝ) : ℂ) *
            (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
            riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := fun I _ => by
      rw [Complex.ofReal_mul, step2_floor_mellin_eq hRH (div_pos hz_pos (hprod_pos I)) hΔ0 hΔ1 hδ0 hδ1, mul_add]
      have h1 : ((∏ e ∈ I, (qBlk K k e * sgnBlk K e) : ℝ) : ℂ) * ((B1 Δ0 1) ^ 2 * ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ)) =
          (B1 Δ0 1) ^ 2 * (z : ℂ) * ∏ e ∈ I, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) := by
        have hc := hcpow_split I 1; simp only [Complex.cpow_one] at hc
        rw [hc, Finset.prod_mul_distrib (f := fun e => ((qBlk K k e * sgnBlk K e : ℝ) : ℂ)) (g := fun e => (mBlk K e : ℂ) ^ (-(1 : ℂ))),
          show (∏ e ∈ I, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ)) = ((∏ e ∈ I, (qBlk K k e * sgnBlk K e) : ℝ) : ℂ) by rw [Complex.ofReal_prod]]; ring
      rw [h1, mul_left_comm ((∏ e ∈ I, (qBlk K k e * sgnBlk K e) : ℝ) : ℂ) (1 / (2 * Real.pi : ℂ)), ← integral_const_mul]
      congr 1; congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← (int_finset_sum_c2 _ _ hint_I).2]
    have hfac : (∫ t : ℝ, ∑ I ∈ (Finset.univ \ J).powersetCard r,
          ((∏ e ∈ I, (qBlk K k e * sgnBlk K e) : ℝ) : ℂ) *
            (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
            riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [g_st, elemSym]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
      rw [hcpow_split I _, Finset.prod_mul_distrib (f := fun e => ((qBlk K k e * sgnBlk K e : ℝ) : ℂ))
        (g := fun e => (mBlk K e : ℂ) ^ (-(((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))),
        show (∏ e ∈ I, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ)) = ((∏ e ∈ I, (qBlk K k e * sgnBlk K e) : ℝ) : ℂ) by rw [Complex.ofReal_prod]]; ring
    rw [hfac]; unfold elemSym; ring
  have hre_eq : |S_step - z * elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r| =
      ‖(S_step : ℂ) - (z : ℂ) * elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r 1‖ := by
    rw [elemSym_one_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hre_eq, hst_eq]
  have hL_le_N : L ≤ N := by linarith [Real.log_le_sub_one_of_pos hb.hN_pos]
  have hres_err : ‖((B1 Δ0 1) ^ 2 - 1) * (z : ℂ) * elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r 1‖ ≤
      (1 / 4 : ℝ) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
    have hb1_sub : ‖B1 Δ0 1 - 1‖ ≤ Δ0 ^ 2 := by
      simpa only [norm_one, mul_one, one_pow] using norm_B1_sub_one_le hΔ0 (z := 1) (by simp; linarith)
    have hb1_le : ‖B1 Δ0 1‖ ≤ 6 := by simpa using norm_B1_div_bound hΔ0 (σ := 1) (by simp; linarith) (t := 0)
    have hsq : ‖(B1 Δ0 1) ^ 2 - 1‖ ≤ 7 * Δ0 ^ 2 := by
      rw [show (B1 Δ0 1) ^ 2 - 1 = (B1 Δ0 1 - 1) * (B1 Δ0 1 + 1) by ring, norm_mul, mul_comm (7 : ℝ)]
      exact mul_le_mul hb1_sub ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) (norm_nonneg _) (by positivity)
    have hz_d : Δ0 ^ 2 * z = z ^ ((1:ℝ)/100) * z ^ (-(99:ℝ)/100) := by
      have hD : Δ0 ^ 2 = z ^ (-(99:ℝ)/50) := by
        dsimp only [Δ0]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hz_pos.le]; congr 1; norm_num
      rw [hD, show z ^ (-(99:ℝ)/50) * z = z ^ (-(99:ℝ)/50) * z ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]; congr 1; norm_num
    have he_le1 : ‖elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r 1‖ ≤ 1 :=
      hes.hs1.trans (pow_le_one₀ (div_nonneg (Real.exp_pos 2).le (Real.rpow_nonneg hb.hN_pos.le _)) ((div_le_one (Real.rpow_pos_of_pos hb.hN_pos _)).mpr (by
        have he2 : Real.exp 2 ≤ 10 := by
          calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 2
            _ ≤ 10 := by norm_num
        have hN5 : (10 : ℝ) ≤ N ^ ((5:ℝ)/4) := by
          have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 5/4)
          rw [← Real.exp_mul] at this; exact (by linarith [Real.add_one_le_exp (50000 : ℝ)] : (10:ℝ) ≤ Real.exp (40000 * (5/4))).trans this
        exact he2.trans hN5)))
    have hz99 : z ^ (-(99:ℝ)/100) ≤ N ^ (-(99:ℝ)/100 * (r : ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos (pow_pos hb.hN_pos r) hsm (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast N r, ← Real.rpow_mul hb.hN_pos.le, show ((K ^ 2 : ℕ) : ℝ) = N from rfl]; ring_nf)
    have hN_sp : 7 * N ^ (-(99:ℝ)/100 * (r : ℝ)) ≤ (1 / 4 : ℝ) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
      have hN49 : (28 : ℝ) ≤ N ^ ((49:ℝ)/100) := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 49/100)
        rw [← Real.exp_mul] at this; exact (by linarith [Real.add_one_le_exp (19600 : ℝ)] : (28:ℝ) ≤ Real.exp (40000 * (49/100))).trans this
      have h1 : N ^ (-(99:ℝ)/100 * (r : ℝ)) ≤ N ^ (-(49:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
        calc N ^ (-(99:ℝ)/100 * (r : ℝ)) ≤ N ^ (-(49:ℝ)/100) * N ^ (-(1:ℝ)/2 * (r : ℝ)) := by
              rw [← Real.rpow_add hb.hN_pos]; exact Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by nlinarith only [hr1])
          _ ≤ N ^ (-(49:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL_pos hL_le_N (by nlinarith only [hr1])) (by positivity)
      have h2 : N ^ (-(49:ℝ)/100) ≤ (28 : ℝ)⁻¹ := by
        rw [show -(49:ℝ)/100 = -((49:ℝ)/100) by ring, Real.rpow_neg hb.hN_pos.le]; exact inv_anti₀ (by norm_num) hN49
      calc 7 * N ^ (-(99:ℝ)/100 * (r : ℝ)) ≤ 7 * ((28 : ℝ)⁻¹ * L ^ (-(1:ℝ)/2 * (r : ℝ))) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (by norm_num)
        _ = (1 / 4) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by ring
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
    calc _ ≤ (7 * Δ0 ^ 2) * z * 1 := by gcongr
      _ = 7 * z ^ ((1:ℝ)/100) * z ^ (-(99:ℝ)/100) := by linear_combination 7 * hz_d
      _ ≤ z ^ ((1:ℝ)/100) * (7 * N ^ (-(99:ℝ)/100 * (r : ℝ))) := by
          rw [mul_comm 7 (z ^ _), mul_assoc]; gcongr
      _ ≤ z ^ ((1:ℝ)/100) * ((1 / 4) * L ^ (-(1:ℝ)/2 * (r : ℝ))) := mul_le_mul_of_nonneg_left hN_sp (by positivity)
      _ = _ := by ring
  set T_cut : ℝ := z ^ 2
  have hT_ge2 : 2 ≤ T_cut := by
    have hz2 : 2 ≤ z := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
    dsimp only [T_cut]; nlinarith only [hz2]
  obtain ⟨hzin_int, hzin_bd⟩ := step2_zeta_L1_int_bound (by linarith : 1 / 2 ≤ 1 / 2 + δ0) (by linarith : 1 / 2 + δ0 ≤ 3 / 4) hΔ0 hΔ1
  obtain ⟨hzt_int, hzt_bd⟩ := step2_zeta_L1_tail_int_bound (by linarith : 1 / 2 ≤ 1 / 2 + δ0) (by linarith : 1 / 2 + δ0 ≤ 3 / 4) hΔ0 hΔ1 hT_ge2
  let d_in : ℝ → ℝ := fun t => (108 * z ^ (1 / 2 + δ0) * E_in) *
    (‖riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / ((1 + Δ0 * |t|) ^ 2 * (1 + |t|)))
  let d_out : ℝ → ℝ := fun t => (36 * z ^ (1 / 2 + δ0)) *
    Set.indicator {u : ℝ | T_cut ≤ |u|}
      (fun u => ‖riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / ((1 + Δ0 * |u|) ^ 2 * |u|)) t
  have hpt : ∀ t : ℝ, ‖g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      d_in t + d_out t := fun t => by
    set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hpow2 : ‖B1 Δ0 s‖ ^ 2 ≤ 36 / (1 + Δ0 * |t|) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hb1_crit t) 2).trans_eq (by rw [div_pow]; norm_num)
    have hdi_nn : 0 ≤ d_in t := by dsimp only [d_in]; positivity
    have hdo_nn : 0 ≤ d_out t := mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
    by_cases ht : |t| ≤ T_cut
    · have hlog_t : Real.log (2 + |t|) ≤ 24 * (r : ℝ) * L :=
        (Real.log_le_log (by positivity) (by linarith : 2 + |t| ≤ 2 + z ^ 2)).trans (by nlinarith only [hlog_z2, hr1, hL_ge1])
      have hsinv : 1 / ‖s‖ ≤ 3 / (1 + |t|) := by
        have hr' : 1 / 2 ≤ ‖s‖ := by
          have h := Complex.abs_re_le_norm s
          rw [show s.re = 1 / 2 + δ0 by dsimp only [s]; simp, abs_of_pos (by linarith)] at h; linarith
        have hi : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
        rw [div_le_div_iff₀ (by linarith) (by linarith [abs_nonneg t])]; linarith
      have hle_in : ‖g_st s * elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r s‖ ≤ d_in t := by
        dsimp only [g_st, d_in]; rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow,
          Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
        calc _ = ‖B1 Δ0 s‖ ^ 2 * ‖riemannZeta s‖ * z ^ (1 / 2 + δ0) * (1 / ‖s‖) *
                ‖elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r s‖ := by ring
          _ ≤ (36 / (1 + Δ0 * |t|) ^ 2) * ‖riemannZeta s‖ * z ^ (1 / 2 + δ0) * (3 / (1 + |t|)) * E_in :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow2 (norm_nonneg _)) (by positivity))
                (by positivity) |>.trans (mul_le_mul_of_nonneg_left hsinv (by positivity)))
                (hes.hcrit_sgn t hlog_t) (norm_nonneg _) (by positivity)
          _ = _ := by dsimp only [s]; field_simp [(show 1 + Δ0 * |t| ≠ 0 by positivity), (show 1 + |t| ≠ 0 by linarith [abs_nonneg t])]; ring
      linarith
    · push Not at ht
      have hsinv : 1 / ‖s‖ ≤ 1 / |t| := one_div_le_one_div_of_le (by linarith) (by simpa [s] using Complex.abs_im_le_norm s)
      have he1 : ‖elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r s‖ ≤ 1 :=
        (hes.htriv_half (sgnBlk K) s hbb.2.1 (by simp [s]; linarith)).trans (pow_le_one₀ (by positivity) (by
          have h3 : (3 : ℝ) ≤ N ^ ((12:ℝ)/25) := by
            have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 12/25)
            rw [← Real.exp_mul] at this; exact (by linarith [Real.add_one_le_exp (19200 : ℝ)] : (3:ℝ) ≤ Real.exp (40000 * (12/25))).trans this
          calc 3 * kp / L * N ^ (-(12:ℝ)/25) ≤ 3 * 1 * N ^ (-(12:ℝ)/25) := by
                rw [mul_div_assoc]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one hL_pos).mpr hkp_L) (by norm_num))
                  (Real.rpow_nonneg hb.hN_pos.le _)
            _ ≤ N ^ ((12:ℝ)/25) * N ^ (-(12:ℝ)/25) := mul_le_mul_of_nonneg_right (by linarith only [h3]) (Real.rpow_nonneg hb.hN_pos.le _)
            _ = 1 := by rw [← Real.rpow_add hb.hN_pos]; norm_num))
      have hle_out : ‖g_st s * elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r s‖ ≤ d_out t := by
        dsimp only [g_st, d_out]; rw [Set.indicator_of_mem (show T_cut ≤ |t| from ht.le),
          norm_mul, norm_div, norm_mul, norm_mul, norm_pow,
          Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
        calc _ = ‖B1 Δ0 s‖ ^ 2 * ‖riemannZeta s‖ * z ^ (1 / 2 + δ0) * (1 / ‖s‖) *
                ‖elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r s‖ := by ring
          _ ≤ (36 / (1 + Δ0 * |t|) ^ 2) * ‖riemannZeta s‖ * z ^ (1 / 2 + δ0) * (1 / |t|) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow2 (norm_nonneg _)) (by positivity))
                (by positivity) |>.trans (mul_le_mul_of_nonneg_left hsinv (by positivity)))
                he1 (norm_nonneg _) (by positivity)
          _ = _ := by
              dsimp only [s]
              field_simp [(show 1 + Δ0 * |t| ≠ 0 by positivity), (show |t| ≠ 0 by linarith)]
      linarith
  have hm_set : MeasurableSet {u : ℝ | T_cut ≤ |u|} := measurableSet_le measurable_const continuous_abs.measurable
  have hi_in : Integrable d_in := hzin_int.const_mul _
  have hi_out : Integrable d_out := ((integrable_indicator_iff hm_set).mpr hzt_int).const_mul _
  have hint_norm : ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (1 / 4 : ℝ) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
    have hnb : ‖∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (108 * z ^ (1 / 2 + δ0) * E_in) * (2 * 10 ^ 6 * (Real.log (2 + Δ0⁻¹)) ^ 2) +
        (36 * z ^ (1 / 2 + δ0)) * (2 * 10 ^ 6 * Real.sqrt (Real.log (2 + T_cut)) / (Δ0 * T_cut) ^ 2) := by
      refine ((MeasureTheory.norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hi_in.add hi_out) (Filter.Eventually.of_forall hpt))).trans ?_
      rw [show (∫ a : ℝ, (d_in + d_out) a) = (∫ a, d_in a) + (∫ a, d_out a) from integral_add hi_in hi_out]
      refine add_le_add ?_ ?_
      · dsimp only [d_in]; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hzin_bd (by positivity)
      · dsimp only [d_out]; rw [integral_const_mul, integral_indicator hm_set]; exact mul_le_mul_of_nonneg_left hzt_bd (by positivity)
    have hb_in : (1 / 6 : ℝ) * ((108 * z ^ (1 / 2 + δ0) * E_in) * (2 * 10 ^ 6 * (Real.log (2 + Δ0⁻¹)) ^ 2)) ≤
        (1 / 8 : ℝ) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
      have hlog_sq : (Real.log (2 + Δ0⁻¹)) ^ 2 ≤ 16 * (r : ℝ) ^ 2 * L ^ 2 := by
        rw [hΔ0_inv]; nlinarith only [hlog_Δinv, Real.log_nonneg (show (1:ℝ) ≤ 2 + z ^ ((99:ℝ)/100) by linarith [Real.rpow_nonneg hz_pos.le ((99:ℝ)/100)])]
      have hz_sp : z ^ (1 / 2 + δ0) = z ^ ((1:ℝ)/100) * z ^ ((49:ℝ)/100 + δ0) := by
        rw [← Real.rpow_add hz_pos]; congr 1; ring
      have hL_sp : L ^ 2 * L ^ (-(5:ℝ)/2 * (r : ℝ)) ≤ L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
        rw [show L ^ 2 = L ^ (2 : ℝ) by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast], ← Real.rpow_add hL_pos]
        exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
      calc _ = 36 * 10 ^ 6 * z ^ ((1:ℝ)/100) * (z ^ ((49:ℝ)/100 + δ0) * E_in) * (Real.log (2 + Δ0⁻¹)) ^ 2 := by rw [hz_sp]; ring
        _ ≤ 36 * 10 ^ 6 * z ^ ((1:ℝ)/100) * (10 ^ (-(18 : ℤ)) * (r : ℝ) ^ (-(2 : ℝ)) * L ^ (-(5:ℝ)/2 * (r : ℝ))) *
              (16 * (r : ℝ) ^ 2 * L ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hperron_key (by positivity)) hlog_sq (sq_nonneg _) (by positivity)
        _ = (36 * 16 * 10 ^ 6 * 10 ^ (-(18 : ℤ))) * z ^ ((1:ℝ)/100) *
              ((r : ℝ) ^ (-(2 : ℝ)) * (r : ℝ) ^ 2) * (L ^ 2 * L ^ (-(5:ℝ)/2 * (r : ℝ))) := by ring
        _ ≤ (1 / 8) * z ^ ((1:ℝ)/100) * 1 * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
            have hrr : (r : ℝ) ^ (-(2 : ℝ)) * (r : ℝ) ^ 2 = 1 := by
              rw [Real.rpow_neg hr_pos.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
            rw [hrr, mul_one, mul_one]
            exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hz_pos.le _)) hL_sp
              (mul_nonneg (pow_nonneg hL_pos.le 2) (Real.rpow_nonneg hL_pos.le _)) (by positivity)
        _ = _ := by ring
    have hb_out : (1 / 6 : ℝ) * ((36 * z ^ (1 / 2 + δ0)) * (2 * 10 ^ 6 * Real.sqrt (Real.log (2 + T_cut)) / (Δ0 * T_cut) ^ 2)) ≤
        (1 / 8 : ℝ) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
      have hz_pw : z ^ (1 / 2 + δ0) / (Δ0 * T_cut) ^ 2 ≤ z ^ ((1:ℝ)/100) * z ^ (-(3:ℝ)/2) := by
        have hdt : (Δ0 * T_cut) ^ 2 = z ^ ((101:ℝ)/50) := by
          dsimp only [Δ0, T_cut]
          rw [show z ^ 2 = z ^ (2 : ℝ) by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_add hz_pos, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hz_pos.le]; norm_num
        rw [hdt, ← Real.rpow_sub hz_pos, ← Real.rpow_add hz_pos]
        have hδ0_sm : δ0 ≤ 1 / 100 := by dsimp only [δ0]; rw [div_le_iff₀ hL_pos]; linarith
        exact Real.rpow_le_rpow_of_exponent_le hz_ge1 (by linarith only [hδ0_sm])
      have hsq_bd : Real.sqrt (Real.log (2 + T_cut)) ≤ 3 * (r : ℝ) * Real.sqrt L := by
        calc _ ≤ Real.sqrt (7 * (r : ℝ) * L) := Real.sqrt_le_sqrt hlog_z2
          _ ≤ Real.sqrt (9 * (r : ℝ) ^ 2 * L) := Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_right (by nlinarith only [hr1]) hL_pos.le)
          _ = 3 * (r : ℝ) * Real.sqrt L := by
              rw [show 9 * (r : ℝ) ^ 2 * L = (3 * (r : ℝ)) ^ 2 * L by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have htail_kill : 36 * 10 ^ 6 * Real.sqrt L * (r : ℝ) * z ^ (-(3:ℝ)/2) ≤ (1 / 8 : ℝ) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
        have hz_N : z ^ (-(3:ℝ)/2) ≤ N ^ (-(3:ℝ)/2 * (r : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (pow_pos hb.hN_pos r) hsm (by norm_num)).trans_eq
            (by rw [← Real.rpow_natCast N r, ← Real.rpow_mul hb.hN_pos.le, show ((K ^ 2 : ℕ) : ℝ) = N from rfl]; ring_nf)
        have h2r : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
        have hN_big : (288 * 10 ^ 6 * 2 : ℝ) ≤ N ^ ((1:ℝ)/2) := by
          have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/2)
          rw [← Real.exp_mul] at this
          have h1 : (288 * 10 ^ 6 * 2 : ℝ) ≤ 2 ^ 30 := by norm_num
          have h2 : (2 : ℝ) ^ 30 ≤ Real.exp 30 := by
            calc (2 : ℝ) ^ 30 ≤ (Real.exp 1) ^ 30 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 30
              _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
          exact h1.trans (h2.trans ((Real.exp_le_exp.mpr (by norm_num)).trans this))
        have hsqL : Real.sqrt L ≤ L ^ ((1:ℝ)/2 * (r : ℝ)) := by
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
        have hprod : Real.sqrt L * (r : ℝ) * N ^ (-(3:ℝ)/2 * (r : ℝ)) ≤
            ((288 * 10 ^ 6 : ℝ)⁻¹) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
          have h1 : Real.sqrt L * N ^ (-(1:ℝ)/2 * (r : ℝ)) ≤ 1 := by
            calc _ ≤ L ^ ((1:ℝ)/2 * (r : ℝ)) * L ^ (-(1:ℝ)/2 * (r : ℝ)) :=
                  mul_le_mul hsqL (Real.rpow_le_rpow_of_nonpos hL_pos hL_le_N (by nlinarith only [hr1])) (by positivity) (by positivity)
              _ = 1 := by rw [← Real.rpow_add hL_pos, show (1 / 2 : ℝ) * (r : ℝ) + -1 / 2 * (r : ℝ) = 0 by ring, Real.rpow_zero]
          have h2 : (r : ℝ) * N ^ (-(1:ℝ)/2 * (r : ℝ)) ≤ (288 * 10 ^ 6 : ℝ)⁻¹ := by
            have h2N : (2 : ℝ) ≤ N ^ ((1:ℝ)/2) / (288 * 10 ^ 6) := by rw [le_div_iff₀ (by norm_num)]; linarith
            calc (r : ℝ) * N ^ (-(1:ℝ)/2 * (r : ℝ)) ≤ (2 : ℝ) ^ r * N ^ (-(1:ℝ)/2 * (r : ℝ)) := by gcongr
              _ ≤ (N ^ ((1:ℝ)/2) / (288 * 10 ^ 6)) ^ r * N ^ (-(1:ℝ)/2 * (r : ℝ)) := by gcongr
              _ = ((288 * 10 ^ 6 : ℝ)⁻¹) ^ r := by
                  rw [div_pow, ← Real.rpow_natCast (N ^ _) r, ← Real.rpow_mul hb.hN_pos.le,
                    show ((K ^ 2 : ℕ) : ℝ) = N from rfl,
                    div_eq_mul_inv, mul_assoc, mul_comm (((288 * 10 ^ 6 : ℝ) ^ r)⁻¹), ← mul_assoc,
                    ← Real.rpow_add hb.hN_pos, show (1:ℝ)/2 * (r : ℝ) + -(1:ℝ)/2 * (r : ℝ) = 0 by ring, Real.rpow_zero, one_mul, inv_pow]
              _ ≤ (288 * 10 ^ 6 : ℝ)⁻¹ := (pow_le_pow_of_le_one (by positivity) (by norm_num) hr).trans_eq (pow_one _)
          have h3 : N ^ (-(1:ℝ)/2 * (r : ℝ)) ≤ L ^ (-(1:ℝ)/2 * (r : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hL_pos hL_le_N (by nlinarith only [hr1])
          have hNsp : N ^ (-(3:ℝ)/2 * (r : ℝ)) = N ^ (-(1:ℝ)/2 * (r : ℝ)) * N ^ (-(1:ℝ)/2 * (r : ℝ)) * N ^ (-(1:ℝ)/2 * (r : ℝ)) := by
            rw [← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos]; congr 1; ring
          rw [hNsp]
          calc Real.sqrt L * (r : ℝ) * (N ^ (-(1:ℝ)/2 * (r : ℝ)) * N ^ (-(1:ℝ)/2 * (r : ℝ)) * N ^ (-(1:ℝ)/2 * (r : ℝ)))
              = (Real.sqrt L * N ^ (-(1:ℝ)/2 * (r : ℝ))) * ((r : ℝ) * N ^ (-(1:ℝ)/2 * (r : ℝ))) * N ^ (-(1:ℝ)/2 * (r : ℝ)) := by ring
            _ ≤ 1 * (288 * 10 ^ 6 : ℝ)⁻¹ * L ^ (-(1:ℝ)/2 * (r : ℝ)) :=
                mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) h3 (by positivity) (by norm_num)
            _ = _ := by ring
        calc 36 * 10 ^ 6 * Real.sqrt L * (r : ℝ) * z ^ (-(3:ℝ)/2)
            ≤ 36 * 10 ^ 6 * (Real.sqrt L * (r : ℝ) * N ^ (-(3:ℝ)/2 * (r : ℝ))) := by
              rw [mul_assoc (36 * 10 ^ 6), mul_assoc (36 * 10 ^ 6)]; gcongr
          _ ≤ 36 * 10 ^ 6 * ((288 * 10 ^ 6 : ℝ)⁻¹ * L ^ (-(1:ℝ)/2 * (r : ℝ))) := by gcongr
          _ = (1 / 8) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by ring
      calc _ = 12 * 10 ^ 6 * (z ^ (1 / 2 + δ0) / (Δ0 * T_cut) ^ 2) * Real.sqrt (Real.log (2 + T_cut)) := by ring
        _ ≤ 12 * 10 ^ 6 * (z ^ ((1:ℝ)/100) * z ^ (-(3:ℝ)/2)) * (3 * (r : ℝ) * Real.sqrt L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz_pw (by norm_num)) hsq_bd (Real.sqrt_nonneg _) (by positivity)
        _ = z ^ ((1:ℝ)/100) * (36 * 10 ^ 6 * Real.sqrt L * (r : ℝ) * z ^ (-(3:ℝ)/2)) := by ring
        _ ≤ z ^ ((1:ℝ)/100) * ((1 / 8) * L ^ (-(1:ℝ)/2 * (r : ℝ))) := by gcongr
        _ = _ := by ring
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hpi : 1 / (2 * Real.pi) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    have h1 := mul_le_mul hpi hnb (norm_nonneg _) (by norm_num)
    linarith
  linarith [norm_add_le (((B1 Δ0 1) ^ 2 - 1) * (z : ℂ) * elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r 1)
    ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))]

end BH04
end
