import Mathlib

noncomputable section
namespace BH04

lemma l2_fac_bound {k d m_d : ℕ} {N L kp M c0 : ℝ}
    (hN_pos : 0 < N) (hN_ge1 : 1 ≤ N) (hL_ge : 40000 ≤ L) (hL_pos : 0 < L)
    (hkp1 : 1 ≤ kp) (hkp_L : kp ≤ L) (hkp_eq : kp = ((k + 1 : ℕ) : ℝ))
    (hM_nn : 0 ≤ M) (hM_N50 : M * N ^ (-(1:ℝ)/50) ≤ kp / L)
    (hN_L10 : L ^ 10 ≤ N ^ ((1:ℝ)/100))
    (hc0_pos : 0 < c0) (hc0_inv_le_L : 1 / c0 ≤ L)
    (hlog_c0 : (10 : ℝ) ^ 30 * kp ^ 26 * (1 / c0) ^ 2 ≤ L)
    (h1c : 1 ≤ 1 / c0)
    (hmd_eq : m_d = 2 * (d + k + 200)) (hmd_pos : 0 < (m_d : ℝ)) (hmd_le_L : (m_d : ℝ) ≤ L) :
    Real.sqrt (6 * (m_d : ℝ) * M) * Real.sqrt (8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d) * N ^ (-(1:ℝ)/50) +
      2 * (m_d : ℝ) * Real.sqrt (6 * (m_d : ℝ) * M) * N ^ (-(1:ℝ)/50) +
      2 * (m_d : ℝ) * Real.sqrt (8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d) * N ^ (-(1:ℝ)/50) +
      4 * (m_d : ℝ) ^ 2 * N ^ (-(1:ℝ)/50) ≤
    c0 / (256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2) := by
  have hd_pow : (m_d : ℝ) ^ 3 / Real.sqrt ((2 : ℝ) ^ d) ≤ (10 : ℝ) ^ 11 * kp ^ 3 := by
    have hnat : ∀ n : ℕ, ((n : ℝ) + 200) ^ 6 ≤ (2 : ℝ) ^ (n + 52) := fun n => by
      induction n with
      | zero => norm_num
      | succ n' ihn =>
        have hrat : ((n' : ℝ) + 1 + 200) ^ 6 ≤ 2 * ((n' : ℝ) + 200) ^ 6 := by
          have h1 : (n' : ℝ) + 1 + 200 ≤ (11 / 10 : ℝ) * ((n' : ℝ) + 200) := by linarith [Nat.cast_nonneg (α := ℝ) n']
          calc ((n' : ℝ) + 1 + 200) ^ 6 ≤ ((11 / 10 : ℝ) * ((n' : ℝ) + 200)) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
            _ = (11 / 10 : ℝ) ^ 6 * ((n' : ℝ) + 200) ^ 6 := mul_pow _ _ _
            _ ≤ 2 * ((n' : ℝ) + 200) ^ 6 := by
                have h98 : ((11 / 10 : ℝ) ^ 6) ≤ 2 := by norm_num
                exact mul_le_mul_of_nonneg_right h98 (pow_nonneg (by positivity) 6)
        calc (((n' + 1 : ℕ) : ℝ) + 200) ^ 6 = ((n' : ℝ) + 1 + 200) ^ 6 := by push_cast; ring_nf
          _ ≤ 2 * ((n' : ℝ) + 200) ^ 6 := hrat
          _ ≤ 2 * (2 : ℝ) ^ (n' + 52) := by linarith
          _ = (2 : ℝ) ^ (n' + 1 + 52) := by rw [pow_succ]; ring
    have hmd_le_p : (m_d : ℝ) ≤ 4 * ((d : ℝ) + 200) * kp := by
      have : (m_d : ℝ) = 2 * ((d : ℝ) + 200 + (k : ℝ)) := by rw [hmd_eq]; push_cast; ring
      rw [this, hkp_eq]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) k]
    have hsq_le : ((m_d : ℝ) ^ 3 / Real.sqrt ((2 : ℝ) ^ d)) ^ 2 ≤ ((10 : ℝ) ^ 11 * kp ^ 3) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
      calc ((m_d : ℝ) ^ 3) ^ 2 = (m_d : ℝ) ^ 6 := by ring
        _ ≤ (4 * ((d : ℝ) + 200) * kp) ^ 6 := pow_le_pow_left₀ hmd_pos.le hmd_le_p 6
        _ = 4096 * kp ^ 6 * ((d : ℝ) + 200) ^ 6 := by ring
        _ ≤ 4096 * kp ^ 6 * (2 : ℝ) ^ (d + 52) := mul_le_mul_of_nonneg_left (hnat d) (by positivity)
        _ = (4096 * (2 : ℝ) ^ 52) * kp ^ 6 * (2 : ℝ) ^ d := by rw [pow_add]; ring
        _ ≤ ((10 : ℝ) ^ 11 * kp ^ 3) ^ 2 * (2 : ℝ) ^ d := by
            rw [mul_pow, show (kp ^ 3) ^ 2 = kp ^ 6 by ring]
            have hc : (4096 * (2 : ℝ) ^ 52) ≤ ((10 : ℝ) ^ 11) ^ 2 := by norm_num
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) 6)) (by positivity)
    nlinarith [div_nonneg (pow_nonneg hmd_pos.le 3) (Real.sqrt_nonneg ((2 : ℝ) ^ d)), mul_nonneg (show (0:ℝ) ≤ 10^11 by norm_num) (pow_nonneg (by linarith : 0 ≤ kp) 3)]
  have hdp_le : ((d + 1 : ℕ) : ℝ) ^ 2 ≤ (m_d : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : d + 1 ≤ m_d)) 2
  have h1 : Real.sqrt (6 * (m_d : ℝ) * M) * Real.sqrt (8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d) * N ^ (-(1:ℝ)/50) ≤
      c0 / (4 * 256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2) := by
    have hsq_eq : Real.sqrt (6 * (m_d : ℝ) * M) * Real.sqrt (8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d) =
        Real.sqrt 48000 * (m_d : ℝ) * M / Real.sqrt ((2 : ℝ) ^ d) := by
      rw [← Real.sqrt_mul (by positivity),
        show 6 * (m_d : ℝ) * M * (8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d) = (48000 * ((m_d : ℝ) * M) ^ 2) / (2 : ℝ) ^ d by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]; ring
    have h480 : Real.sqrt 48000 ≤ 250 := (Real.sqrt_le_sqrt (by norm_num : (48000:ℝ) ≤ 250^2)).trans_eq (Real.sqrt_sq (by norm_num))
    rw [hsq_eq, show Real.sqrt 48000 * (m_d : ℝ) * M / Real.sqrt ((2 : ℝ) ^ d) * N ^ (-(1:ℝ)/50) =
      Real.sqrt 48000 * ((m_d : ℝ) / Real.sqrt ((2 : ℝ) ^ d)) * (M * N ^ (-(1:ℝ)/50)) by ring]
    have hstep1 : Real.sqrt 48000 * ((m_d : ℝ) / Real.sqrt ((2 : ℝ) ^ d)) * (M * N ^ (-(1:ℝ)/50)) ≤
        250 * ((m_d : ℝ) / Real.sqrt ((2 : ℝ) ^ d)) * (kp / L) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h480 (div_nonneg hmd_pos.le (Real.sqrt_nonneg _)))
        hM_N50 (mul_nonneg hM_nn (Real.rpow_nonneg hN_pos.le _)) (by positivity)
    have hstep2 : 250 * ((m_d : ℝ) / Real.sqrt ((2 : ℝ) ^ d)) * (kp / L) ≤
        c0 / (4 * 256 * 1024 * (m_d : ℝ) ^ 2) := by
      rw [show 250 * ((m_d : ℝ) / Real.sqrt ((2 : ℝ) ^ d)) * (kp / L) =
        (250 * (m_d : ℝ) * kp) / (Real.sqrt ((2 : ℝ) ^ d) * L) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h1' : (250 * 4 * 256 * 1024 : ℝ) * ((m_d : ℝ) ^ 3 / Real.sqrt ((2 : ℝ) ^ d)) * kp * (1 / c0) ≤ L := by
        have hkp4 : kp ^ 4 ≤ kp ^ 26 := pow_le_pow_right₀ hkp1 (by norm_num)
        have hc2 : 1 / c0 ≤ (1 / c0) ^ 2 := le_self_pow₀ h1c (by norm_num)
        calc (250 * 4 * 256 * 1024 : ℝ) * ((m_d : ℝ) ^ 3 / Real.sqrt ((2 : ℝ) ^ d)) * kp * (1 / c0)
            ≤ (250 * 4 * 256 * 1024 : ℝ) * ((10 : ℝ) ^ 11 * kp ^ 3) * kp * (1 / c0) := by
              have ha := mul_le_mul_of_nonneg_left hd_pow (by norm_num : (0:ℝ) ≤ 250 * 4 * 256 * 1024)
              have hb := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ kp)
              exact mul_le_mul_of_nonneg_right hb (by positivity)
          _ = ((250 * 4 * 256 * 1024 : ℝ) * (10 : ℝ) ^ 11) * kp ^ 4 * (1 / c0) := by ring
          _ ≤ (10 : ℝ) ^ 30 * kp ^ 26 * (1 / c0) ^ 2 := by
              have ha := mul_le_mul (by norm_num : (250 * 4 * 256 * 1024 : ℝ) * (10 : ℝ) ^ 11 ≤ (10 : ℝ) ^ 30) hkp4 (pow_nonneg (by linarith) 4) (by norm_num)
              exact mul_le_mul ha hc2 (by positivity) (by positivity)
          _ ≤ L := hlog_c0
      have h2' := mul_le_mul_of_nonneg_left h1' hc0_pos.le
      rw [show c0 * ((250 * 4 * 256 * 1024 : ℝ) * ((m_d : ℝ) ^ 3 / Real.sqrt ((2 : ℝ) ^ d)) * kp * (1 / c0)) =
        (250 * 4 * 256 * 1024 : ℝ) * ((m_d : ℝ) ^ 3 / Real.sqrt ((2 : ℝ) ^ d)) * kp by field_simp [hc0_pos.ne']] at h2'
      have hmul := mul_le_mul_of_nonneg_right h2' (Real.sqrt_nonneg ((2 : ℝ) ^ d))
      have hne : Real.sqrt ((2 : ℝ) ^ d) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hlhs : 250 * (m_d : ℝ) * kp * (4 * 256 * 1024 * (m_d : ℝ) ^ 2) =
          (250 * 4 * 256 * 1024 : ℝ) * ((m_d : ℝ) ^ 3 / Real.sqrt ((2 : ℝ) ^ d)) * kp * Real.sqrt ((2 : ℝ) ^ d) := by
        field_simp [hne]
      linarith [show c0 * (Real.sqrt ((2 : ℝ) ^ d) * L) = c0 * L * Real.sqrt ((2 : ℝ) ^ d) by ring]
    have hstep3 : c0 / (4 * 256 * 1024 * (m_d : ℝ) ^ 2) ≤ c0 / (4 * 256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left hc0_pos.le (by positivity) (mul_le_mul_of_nonneg_left hdp_le (by norm_num))
    exact (hstep1.trans hstep2).trans hstep3
  have hN_100 : (10 : ℝ) ^ 10 * L ^ 4 * (1 / c0) * (kp / L) ≤ N ^ ((1:ℝ)/100) := by
    have hkp_L' : kp / L ≤ 1 := (div_le_one hL_pos).mpr hkp_L
    have h10 : (10 : ℝ) ^ 10 ≤ L ^ 5 := by
      calc (10 : ℝ) ^ 10 = (100 : ℝ) ^ 5 := by norm_num
        _ ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
    have hL4 : 0 ≤ L ^ 4 := pow_nonneg hL_pos.le 4
    calc (10 : ℝ) ^ 10 * L ^ 4 * (1 / c0) * (kp / L)
        ≤ (L ^ 5 * L ^ 4) * L * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right h10 hL4) hc0_inv_le_L (by positivity) (by positivity))
            hkp_L' (by positivity) (by positivity)
      _ = L ^ 10 := by ring
      _ ≤ N ^ ((1:ℝ)/100) := hN_L10
  have hsqrt_M : Real.sqrt (6 * (m_d : ℝ) * M) * N ^ (-(1:ℝ)/50) ≤ Real.sqrt (6 * L * (kp / L)) * N ^ (-(1:ℝ)/100) := by
    have h1' : M = (M * N ^ (-(1:ℝ)/50)) * N ^ ((1:ℝ)/50) := by rw [mul_assoc, ← Real.rpow_add hN_pos]; norm_num
    have h2' : Real.sqrt (N ^ ((1:ℝ)/50)) = N ^ ((1:ℝ)/100) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
    have hsq_le : Real.sqrt (6 * (m_d : ℝ) * (M * N ^ (-(1:ℝ)/50))) ≤ Real.sqrt (6 * L * (kp / L)) :=
      Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left hmd_le_L (by norm_num)) hM_N50 (mul_nonneg hM_nn (Real.rpow_nonneg hN_pos.le _)) (by positivity))
    calc Real.sqrt (6 * (m_d : ℝ) * M) * N ^ (-(1:ℝ)/50)
        = Real.sqrt (6 * (m_d : ℝ) * (M * N ^ (-(1:ℝ)/50))) * (Real.sqrt (N ^ ((1:ℝ)/50)) * N ^ (-(1:ℝ)/50)) := by
          conv_lhs => rw [h1']
          rw [show 6 * (m_d : ℝ) * (M * N ^ (-(1:ℝ)/50) * N ^ ((1:ℝ)/50)) =
            (6 * (m_d : ℝ) * (M * N ^ (-(1:ℝ)/50))) * N ^ ((1:ℝ)/50) by ring, Real.sqrt_mul (by positivity)]; ring
      _ = Real.sqrt (6 * (m_d : ℝ) * (M * N ^ (-(1:ℝ)/50))) * N ^ (-(1:ℝ)/100) := by
          rw [h2', ← Real.rpow_add hN_pos, show (1:ℝ)/100 + -(1:ℝ)/50 = -(1:ℝ)/100 by norm_num]
      _ ≤ Real.sqrt (6 * L * (kp / L)) * N ^ (-(1:ℝ)/100) :=
          mul_le_mul_of_nonneg_right hsq_le (Real.rpow_nonneg hN_pos.le _)
  have hsqrt_kpL : Real.sqrt (6 * L * (kp / L)) ≤ 3 * kp := by
    rw [show 6 * L * (kp / L) = 6 * kp by field_simp [hL_pos.ne']]
    exact (Real.sqrt_le_sqrt (by nlinarith : 6 * kp ≤ (3 * kp) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
  have hsqrt_bd : Real.sqrt (6 * (m_d : ℝ) * M) * N ^ (-(1:ℝ)/50) ≤ 3 * kp * N ^ (-(1:ℝ)/100) :=
    hsqrt_M.trans (mul_le_mul_of_nonneg_right hsqrt_kpL (Real.rpow_nonneg hN_pos.le _))
  have h300_bd : 300 * L * kp * N ^ (-(1:ℝ)/100) ≤ c0 / (4 * 256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2) := by
    have hstep : 300 * L * kp * N ^ (-(1:ℝ)/100) ≤ c0 / (4 * 256 * 1024 * (m_d : ℝ) ^ 2) := by
      rw [show -(1:ℝ)/100 = -((1:ℝ)/100) by ring, Real.rpow_neg hN_pos.le,
        ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hN_100 hc0_pos.le
      rw [show c0 * ((10 : ℝ) ^ 10 * L ^ 4 * (1 / c0) * (kp / L)) = (10 : ℝ) ^ 10 * L ^ 3 * kp by
        field_simp [hc0_pos.ne', hL_pos.ne']] at hmul
      have hmd2 : (m_d : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hmd_pos.le hmd_le_L 2
      have hL3 : 0 ≤ L ^ 3 * kp := mul_nonneg (pow_nonneg hL_pos.le 3) (by linarith)
      calc 300 * L * kp * (4 * 256 * 1024 * (m_d : ℝ) ^ 2)
          ≤ 300 * L * kp * (4 * 256 * 1024 * L ^ 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmd2 (by norm_num)) (by positivity)
        _ = (300 * 4 * 256 * 1024 : ℝ) * (L ^ 3 * kp) := by ring
        _ ≤ (10 : ℝ) ^ 10 * (L ^ 3 * kp) := mul_le_mul_of_nonneg_right (by norm_num) hL3
        _ ≤ c0 * N ^ ((1:ℝ)/100) := by linarith
    exact hstep.trans (div_le_div_of_nonneg_left hc0_pos.le (by positivity) (mul_le_mul_of_nonneg_left hdp_le (by norm_num)))
  have h2 : 2 * (m_d : ℝ) * Real.sqrt (6 * (m_d : ℝ) * M) * N ^ (-(1:ℝ)/50) ≤
      c0 / (4 * 256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2) := by
    calc 2 * (m_d : ℝ) * Real.sqrt (6 * (m_d : ℝ) * M) * N ^ (-(1:ℝ)/50)
        = 2 * (m_d : ℝ) * (Real.sqrt (6 * (m_d : ℝ) * M) * N ^ (-(1:ℝ)/50)) := by ring
      _ ≤ 2 * L * (3 * kp * N ^ (-(1:ℝ)/100)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmd_le_L (by norm_num)) hsqrt_bd
            (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hN_pos.le _)) (by positivity)
      _ ≤ 300 * L * kp * N ^ (-(1:ℝ)/100) := by
          have : 0 ≤ L * kp * N ^ (-(1:ℝ)/100) := mul_nonneg (mul_nonneg hL_pos.le (by linarith)) (Real.rpow_nonneg hN_pos.le _)
          linarith
      _ ≤ c0 / (4 * 256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2) := h300_bd
  have h3 : 2 * (m_d : ℝ) * Real.sqrt (8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d) * N ^ (-(1:ℝ)/50) ≤
      c0 / (4 * 256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2) := by
    have hle_M : 8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d ≤ 2000 * (6 * (m_d : ℝ) * M) := by
      rw [div_le_iff₀ (by positivity)]
      have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      nlinarith [mul_nonneg hmd_pos.le hM_nn]
    have hsqrt_le : Real.sqrt (8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d) ≤ 50 * Real.sqrt (6 * (m_d : ℝ) * M) :=
      (Real.sqrt_le_sqrt hle_M).trans ((Real.sqrt_mul (by norm_num) _).le.trans
        (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (by norm_num : (2000:ℝ) ≤ 50^2)).trans_eq (Real.sqrt_sq (by norm_num))) (Real.sqrt_nonneg _)))
    calc 2 * (m_d : ℝ) * Real.sqrt (8000 * (m_d : ℝ) * M / (2 : ℝ) ^ d) * N ^ (-(1:ℝ)/50)
        ≤ 100 * (m_d : ℝ) * (Real.sqrt (6 * (m_d : ℝ) * M) * N ^ (-(1:ℝ)/50)) := by
          have := mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hmd_pos.le)
          have := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hN_pos.le (-(1:ℝ)/50))
          linarith
      _ ≤ 100 * L * (3 * kp * N ^ (-(1:ℝ)/100)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmd_le_L (by norm_num)) hsqrt_bd
            (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hN_pos.le _)) (by positivity)
      _ = 300 * L * kp * N ^ (-(1:ℝ)/100) := by ring
      _ ≤ c0 / (4 * 256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2) := h300_bd
  have h4 : 4 * (m_d : ℝ) ^ 2 * N ^ (-(1:ℝ)/50) ≤
      c0 / (4 * 256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2) := by
    rw [show -(1:ℝ)/50 = -((1:ℝ)/50) by ring, Real.rpow_neg hN_pos.le,
      ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _) (by positivity)]
    have hN_50 : (10 : ℝ) ^ 10 * L ^ 4 * (1 / c0) ≤ N ^ ((1:ℝ)/50) := by
      have h10 : (10 : ℝ) ^ 10 ≤ L ^ 5 := by
        calc (10 : ℝ) ^ 10 = (100 : ℝ) ^ 5 := by norm_num
          _ ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      have h1' : (10 : ℝ) ^ 10 * L ^ 4 * (1 / c0) ≤ L ^ 10 := by
        calc (10 : ℝ) ^ 10 * L ^ 4 * (1 / c0)
            ≤ (L ^ 5 * L ^ 4) * L := mul_le_mul (mul_le_mul_of_nonneg_right h10 (pow_nonneg hL_pos.le 4)) hc0_inv_le_L (by positivity) (by positivity)
          _ = L ^ 10 := by ring
      exact (h1'.trans hN_L10).trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
    have hmul := mul_le_mul_of_nonneg_left hN_50 hc0_pos.le
    rw [show c0 * ((10 : ℝ) ^ 10 * L ^ 4 * (1 / c0)) = (10 : ℝ) ^ 10 * L ^ 4 by field_simp [hc0_pos.ne']] at hmul
    have hmd4 : (m_d : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ hmd_pos.le hmd_le_L 4
    calc 4 * (m_d : ℝ) ^ 2 * (4 * 256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2)
        ≤ 4 * (m_d : ℝ) ^ 2 * (4 * 256 * 1024 * (m_d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdp_le (by norm_num)) (by positivity)
      _ = (4 * 4 * 256 * 1024 : ℝ) * (m_d : ℝ) ^ 4 := by ring
      _ ≤ (10 : ℝ) ^ 10 * L ^ 4 := mul_le_mul (by norm_num) hmd4 (pow_nonneg hmd_pos.le 4) (by norm_num)
      _ ≤ c0 * N ^ ((1:ℝ)/50) := hmul
  have h4eq : 4 * (c0 / (4 * 256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2)) = c0 / (256 * 1024 * ((d + 1 : ℕ) : ℝ) ^ 2) := by ring
  linarith

end BH04
end
