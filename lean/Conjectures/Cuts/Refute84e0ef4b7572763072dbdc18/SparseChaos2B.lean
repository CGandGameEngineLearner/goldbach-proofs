import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2A
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2L2B
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.SparseChaos2L3
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock3
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Assembly2A

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical

/-- Helper: `log^2 N ≤ N^(1/100)` and `N^(1/100) * log N` tail dominance for `N ≥ exp 40000`. -/
private lemma blk_L_le_N200 {N : ℝ} (hN_exp : Real.exp 40000 ≤ N) :
    Real.log N ≤ N ^ ((1:ℝ)/200) := by
  have hN_pos : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN_exp
  have hN_ge1 : 1 ≤ N := by linarith [Real.add_one_le_exp (40000 : ℝ)]
  have hl := log_pow_le_rpow hN_ge1 (k := 1) (by norm_num) (α := 1 / 400) (by norm_num)
  simp only [pow_one, Nat.cast_one] at hl
  have h400 : (400 : ℝ) ≤ N ^ ((1:ℝ)/400) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le hN_exp (by norm_num : (0:ℝ) ≤ 1/400)
    rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 400) = 100 by norm_num] at h
    have h2 : (400 : ℝ) ≤ Real.exp 100 := by
      calc (400 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
        _ ≤ (Real.exp 1) ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 9
        _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
    exact h2.trans h
  calc Real.log N ≤ 400 * N ^ ((1:ℝ)/400) := by linarith
    _ ≤ N ^ ((1:ℝ)/400) * N ^ ((1:ℝ)/400) := by gcongr
    _ = N ^ ((1:ℝ)/200) := by rw [← Real.rpow_add hN_pos]; norm_num

set_option maxHeartbeats 600000 in
/-- Shared balanced-coloring chaos tail for `m_lp = 2 * ⌈log N⌉₊` covering Cases A, B, and C1. -/
private lemma blk_balanced_tail (hRH : RiemannHypothesis) {K k l r : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hl1 : 1 ≤ l) (hlD : l ≤ D0Blk K k) (hrD : r ≤ D0Blk K k)
    {B_eff t_thr : ℝ} (hB_nn : 0 ≤ B_eff) (hB_le1 : B_eff ≤ 1) (ht_pos : 0 < t_thr)
    (ht_inv : 1 / t_thr ≤ (1 / etaScaleBlk k) * (4 : ℝ) ^ (l + r))
    (hmain_le : B_eff * (217 * Real.sqrt (((k + 1 : ℕ) : ℝ) / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l / t_thr ≤
      (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r))
    (c : Finset (BlkIdx K) → ℝ)
    (hc : ∀ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      |c J| ≤ B_eff * ((K ^ 2 : ℕ) : ℝ) ^ (-(l : ℝ) / 100)) :
    probE (qBlk K k) (fun ω =>
      if t_thr ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          c J * ∏ e ∈ J, etaE (qBlk K k) e ω|
      then 1 else 0) ≤ ((K ^ 2 : ℕ) : ℝ) ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ)) := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hkp_L : kp ≤ L := by
    have h1 := hk_big_of_log_ge hlog
    by_contra hgt; push Not at hgt
    have : L ^ 3 < kp ^ 3 := pow_lt_pow_left₀ hgt hL_pos.le (by norm_num)
    have : kp ^ 3 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    linarith [show kp ^ 52 ≤ 10 ^ 100 * kp ^ 52 by linarith [show 0 ≤ kp ^ 52 by positivity]]
  have hqb := q_bounds hRH hK hkp_L
  set M : ℝ := (MBlk K k : ℝ)
  set Q : ℝ := 3 * M
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hb.hN_pos _)) (by linarith)) hqb.hM_lo
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  set q_max : ℝ := q00Blk K k * (Real.log (9 * N)) ^ 2
  have hlog9_ge15 : 15 ≤ Real.log (9 * N) := by
    have : Real.log N ≤ Real.log (9 * N) := Real.log_le_log hb.hN_pos (by linarith [hb.hN_pos]); linarith [show Real.log N = L from rfl]
  have hlog9_le : Real.log (9 * N) ≤ 2 * L := by
    have : 9 * N ≤ N ^ 2 := by nlinarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
    have := Real.log_le_log (mul_pos (by norm_num) hb.hN_pos) this
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hqm_pos : 0 < q_max := mul_pos (div_pos hM_pos (mul_pos (by norm_num) hb.hN_pos)) (pow_pos (by linarith) 2)
  have hq_le : ∀ e : BlkIdx K, qBlk K k e ≤ q_max := fun e => by
    cases e with
    | inl ab => exact hqb.hq0_pt ab
    | inr p =>
      refine (hqb.hq1_pt p).trans ?_
      rw [show ((K ^ 2 : ℕ) : ℝ) = N from rfl]
      dsimp only [q_max]
      calc 15 * q00Blk K k * Real.log (9 * N)
          = q00Blk K k * (15 * Real.log (9 * N)) := by ring
        _ ≤ q00Blk K k * (Real.log (9 * N) * Real.log (9 * N)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog9_ge15 (by linarith)) (div_nonneg hM_pos.le (mul_pos (by norm_num) hb.hN_pos).le)
        _ = q00Blk K k * (Real.log (9 * N)) ^ 2 := by rw [sq]
  set m_lp : ℕ := 2 * ⌈L⌉₊
  have hmlp_ge : 2 * L ≤ (m_lp : ℝ) := by
    have h1 := Nat.le_ceil L; dsimp only [m_lp]; push_cast; linarith
  have hmlp_le : (m_lp : ℝ) ≤ 3 * L := by
    have h1 := Nat.ceil_lt_add_one hL_pos.le; dsimp only [m_lp]; push_cast; linarith
  have hmlp_pos : 1 ≤ m_lp := by
    have : (1 : ℝ) ≤ (m_lp : ℝ) := by linarith
    exact_mod_cast this
  have hcard_idx : (Fintype.card (BlkIdx K) : ℝ) ≤ 25 * N := by
    have hqa : (QaSet K).card ≤ 2 * K := (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ico])
    have hqb' : (QbSet K).card ≤ 4 * K := (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ico])
    have hq1 : (Q1Set K).card ≤ U1Blk K := (Finset.card_filter_le _ _).trans (by simp [Nat.card_Ico])
    have hU1 : (U1Blk K : ℝ) ≤ 9 * N := hb.hU1_hi
    have htot : (Fintype.card (BlkIdx K) : ℝ) = (QaSet K).card * (QbSet K).card + (Q1Set K).card := by
      simp [BlkIdx, Fintype.card_sum, Finset.card_product]
    rw [htot]
    have hprod : ((QaSet K).card : ℝ) * ((QbSet K).card : ℝ) ≤ 8 * N := by
      calc _ ≤ (2 * (K : ℝ)) * (4 * (K : ℝ)) := mul_le_mul (by exact_mod_cast hqa) (by exact_mod_cast hqb') (Nat.cast_nonneg _) (by positivity)
        _ = 8 * N := by dsimp only [N]; rw [hb.hN_eq]; ring
    linarith [(by exact_mod_cast hq1 : ((Q1Set K).card : ℝ) ≤ U1Blk K)]
  set B : ℝ := B_eff * N ^ (-(l : ℝ) / 100)
  have hB_nn' : 0 ≤ B := by positivity
  have hbc := balanced_chaos_coloring_Lp hqb.hq01 hl1 hmlp_pos hQ_pos hqm_pos hB_nn' hqb.hsum_all hq_le c hc
  have hL_N200 : L ≤ N ^ ((1:ℝ)/200) := blk_L_le_N200 hb.hN_exp
  have hgood_term : B * ((Real.exp 1 * 8 * (Real.sqrt (4 * (m_lp : ℝ) * Q / (l : ℝ)) + 2 * (m_lp : ℝ))) ^ l *
      (Fintype.card (BlkIdx K) : ℝ) ^ (((l - 1 : ℕ) : ℝ) / (2 * (m_lp : ℝ)))) ≤
      (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) * t_thr := by
    have hcard_p : (Fintype.card (BlkIdx K) : ℝ) ^ (((l - 1 : ℕ) : ℝ) / (2 * (m_lp : ℝ))) ≤ (3 / 2 : ℝ) ^ l := by
      have hexp : ((l - 1 : ℕ) : ℝ) / (2 * (m_lp : ℝ)) ≤ (l : ℝ) / (4 * L) :=
        div_le_div₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le l 1) (by positivity) (by linarith)
      calc _ ≤ (25 * N) ^ (((l - 1 : ℕ) : ℝ) / (2 * (m_lp : ℝ))) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_idx (by positivity)
        _ ≤ (25 * N) ^ ((l : ℝ) / (4 * L)) := Real.rpow_le_rpow_of_exponent_le (by linarith [hb.hN_ge1]) hexp
        _ = ((25 * N) ^ (1 / (4 * L))) ^ l := by
            rw [← Real.rpow_natCast _ l, ← Real.rpow_mul (by positivity)]; congr 1; ring
        _ ≤ (3 / 2 : ℝ) ^ l := pow_le_pow_left₀ (by positivity) (by
            have h25 : 25 * N ≤ Real.exp (L + 4) := by
              rw [Real.exp_add, Real.exp_log hb.hN_pos]
              have he4 : (25 : ℝ) ≤ Real.exp 4 := by
                have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 4 by norm_num) 5
                norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
              nlinarith
            calc (25 * N) ^ (1 / (4 * L)) ≤ (Real.exp (L + 4)) ^ (1 / (4 * L)) :=
                  Real.rpow_le_rpow (by positivity) h25 (by positivity)
              _ = Real.exp ((L + 4) / (4 * L)) := by rw [← Real.exp_mul]; congr 1; ring
              _ ≤ Real.exp (1 / 3) := Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
              _ ≤ 3 / 2 := by
                  have h := Real.exp_bound (x := 1 / 3) (by norm_num) (n := 2) (by norm_num)
                  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
                    Nat.cast_one, div_one, pow_one, Nat.succ_eq_add_one, Nat.factorial_one, zero_add] at h
                  have h2 := (abs_le.mp h).2; norm_num [Nat.factorial] at h2; linarith) l
    have hsq_bd : Real.sqrt (4 * (m_lp : ℝ) * Q / (l : ℝ)) ≤ 6 * Real.sqrt (kp / (l : ℝ)) * N ^ ((1:ℝ)/100) := by
      have h1 : 4 * (m_lp : ℝ) * Q / (l : ℝ) ≤ 36 * (kp / (l : ℝ)) * N ^ ((1:ℝ)/50) := by
        have hQ_le : Q ≤ 3 * kp * N ^ ((1:ℝ)/50) / L :=
          (mul_le_mul_of_nonneg_left hqb.hM_le (by norm_num)).trans_eq (by ring)
        calc 4 * (m_lp : ℝ) * Q / (l : ℝ) ≤ 4 * (3 * L) * (3 * kp * N ^ ((1:ℝ)/50) / L) / (l : ℝ) := by gcongr
          _ = 36 * (kp / (l : ℝ)) * N ^ ((1:ℝ)/50) := by field_simp [hL_pos.ne']; ring
      refine (Real.sqrt_le_sqrt h1).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 36 = 6 by norm_num [Real.sqrt_eq_iff_eq_sq],
        show Real.sqrt (N ^ ((1:ℝ)/50)) = N ^ ((1:ℝ)/100) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hb.hN_pos.le,
            show (1:ℝ)/50 * (1/2) = (1:ℝ)/100 by norm_num]]
    have hmlp_N : 2 * (m_lp : ℝ) ≤ (1 / 10 ^ 22 : ℝ) * N ^ ((1:ℝ)/100) := by
      have hN200 : (6 : ℝ) * 10 ^ 22 ≤ N ^ ((1:ℝ)/200) := by
        have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/200)
        rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 200) = 200 by norm_num] at h
        have h2 : (6 : ℝ) * 10 ^ 22 ≤ Real.exp 200 := by
          calc (6 : ℝ) * 10 ^ 22 ≤ (2 : ℝ) ^ 80 := by norm_num
            _ ≤ (Real.exp 1) ^ 80 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 80
            _ = Real.exp 80 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ Real.exp 200 := Real.exp_le_exp.mpr (by norm_num)
        exact h2.trans h
      calc 2 * (m_lp : ℝ) ≤ 6 * L := by linarith
        _ ≤ 6 * N ^ ((1:ℝ)/200) := by linarith
        _ = (1 / 10 ^ 22 : ℝ) * ((6 * 10 ^ 22) * N ^ ((1:ℝ)/200)) := by ring
        _ ≤ (1 / 10 ^ 22 : ℝ) * (N ^ ((1:ℝ)/200) * N ^ ((1:ℝ)/200)) := by gcongr
        _ = (1 / 10 ^ 22 : ℝ) * N ^ ((1:ℝ)/100) := by
            rw [← Real.rpow_add hb.hN_pos, show (1:ℝ)/200 + (1:ℝ)/200 = (1:ℝ)/100 by norm_num]
    have hpow_cancel : N ^ (-(l : ℝ) / 100) * (N ^ ((1:ℝ)/100)) ^ l = 1 := by
      rw [← Real.rpow_natCast _ l, ← Real.rpow_mul hb.hN_pos.le, ← Real.rpow_add hb.hN_pos]
      convert Real.rpow_zero N; ring
    have hinner : Real.exp 1 * 8 * (Real.sqrt (4 * (m_lp : ℝ) * Q / (l : ℝ)) + 2 * (m_lp : ℝ)) * (3 / 2) ≤
        (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) * N ^ ((1:ℝ)/100) := by
      have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc _ ≤ 3 * 8 * (6 * Real.sqrt (kp / (l : ℝ)) * N ^ ((1:ℝ)/100) + (1 / 10 ^ 22 : ℝ) * N ^ ((1:ℝ)/100)) * (3 / 2) := by gcongr
        _ = (216 * Real.sqrt (kp / (l : ℝ)) + 36 / 10 ^ 22) * N ^ ((1:ℝ)/100) := by ring
        _ ≤ (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) * N ^ ((1:ℝ)/100) :=
            mul_le_mul_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) (by norm_num))
              (Real.rpow_nonneg hb.hN_pos.le _)
    calc B * ((Real.exp 1 * 8 * (Real.sqrt (4 * (m_lp : ℝ) * Q / (l : ℝ)) + 2 * (m_lp : ℝ))) ^ l *
            (Fintype.card (BlkIdx K) : ℝ) ^ (((l - 1 : ℕ) : ℝ) / (2 * (m_lp : ℝ))))
        ≤ B_eff * N ^ (-(l : ℝ) / 100) *
            ((Real.exp 1 * 8 * (Real.sqrt (4 * (m_lp : ℝ) * Q / (l : ℝ)) + 2 * (m_lp : ℝ))) ^ l * (3 / 2 : ℝ) ^ l) := by gcongr
      _ = B_eff * N ^ (-(l : ℝ) / 100) *
            (Real.exp 1 * 8 * (Real.sqrt (4 * (m_lp : ℝ) * Q / (l : ℝ)) + 2 * (m_lp : ℝ)) * (3 / 2)) ^ l := by
          rw [← mul_pow]
      _ ≤ B_eff * N ^ (-(l : ℝ) / 100) *
            ((217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) * N ^ ((1:ℝ)/100)) ^ l := by gcongr
      _ = B_eff * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l *
            (N ^ (-(l : ℝ) / 100) * (N ^ ((1:ℝ)/100)) ^ l) := by rw [mul_pow]; ring
      _ = B_eff * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l := by rw [hpow_cancel, mul_one]
      _ ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) * t_thr := (div_le_iff₀ ht_pos).mp hmain_le
  -- Bound the bad-coloring term by `(1/2) * (1/8)^(l+r) * t_thr`
  have hbad_term : B * ((Real.exp 1 * (Fintype.card (BlkIdx K) : ℝ)) ^ l *
      ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)))) ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) * t_thr := by
    have hD0_le : (D0Blk K k : ℝ) ≤ 2001 * N ^ ((1:ℝ)/100) := by
      have h1 : (D0Blk K k : ℝ) < 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) + 1 :=
        Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) by positivity)
      have hM_N50 : (MBlk K k : ℝ) ≤ N ^ ((1:ℝ)/50) := by
        calc (MBlk K k : ℝ) ≤ kp * N ^ ((1:ℝ)/50) / L := hqb.hM_le
          _ ≤ L * N ^ ((1:ℝ)/50) / L := by gcongr
          _ = N ^ ((1:ℝ)/50) := mul_div_cancel_left₀ _ hL_pos.ne'
      have hfrac : (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) ≤ N ^ ((1:ℝ)/100) := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hb.hN_pos _)]
        calc (MBlk K k : ℝ) ≤ N ^ ((1:ℝ)/50) := hM_N50
          _ = N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/100) := by
              rw [← Real.rpow_add hb.hN_pos]; exact congrArg (N ^ ·) (by norm_num)
      have h2 : 1 ≤ N ^ ((1:ℝ)/100) := Real.one_le_rpow hb.hN_ge1 (by norm_num)
      have h2000 : 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) ≤ 2000 * N ^ ((1:ℝ)/100) := by
        rw [mul_div_assoc]; linarith
      linarith
    have hl_le_D0 : (l : ℝ) ≤ 2001 * N ^ ((1:ℝ)/100) := (by exact_mod_cast hlD : (l:ℝ) ≤ _).trans hD0_le
    have hr_le_D0 : (r : ℝ) ≤ 2001 * N ^ ((1:ℝ)/100) := (by exact_mod_cast hrD : (r:ℝ) ≤ _).trans hD0_le
    have hQ_rat : N ^ ((9:ℝ)/10) ≤ Q / (4 * (l : ℝ) * q_max) := by
      have hqm_le : q_max ≤ 2 * M * L ^ 2 / N := by
        dsimp only [q_max]; unfold q00Blk
        calc M / (2 * N) * (Real.log (9 * N)) ^ 2 ≤ M / (2 * N) * (2 * L) ^ 2 := by gcongr
          _ = 2 * M * L ^ 2 / N := by ring
      have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl1
      calc N ^ ((9:ℝ)/10) ≤ 3 * N ^ ((99:ℝ)/100) / (16008 * L ^ 2) := by
            rw [le_div_iff₀ (by positivity)]
            have h16 : 16008 * L ^ 2 ≤ 3 * N ^ ((9:ℝ)/100) := by
              have hN8 : (16008 : ℝ) ≤ N ^ ((8:ℝ)/100) := by
                have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 8/100)
                rw [← Real.exp_mul, show (40000 : ℝ) * (8 / 100) = 3200 by norm_num] at h
                have h2e' : (16008 : ℝ) ≤ Real.exp 3200 := by
                  calc (16008 : ℝ) ≤ (2 : ℝ) ^ 14 := by norm_num
                    _ ≤ (Real.exp 1) ^ 14 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 14
                    _ = Real.exp 14 := by rw [← Real.exp_nat_mul]; norm_num
                    _ ≤ Real.exp 3200 := Real.exp_le_exp.mpr (by norm_num)
                exact h2e'.trans h
              have hL2 : L ^ 2 ≤ N ^ ((1:ℝ)/100) :=
                (pow_le_pow_left₀ hL_pos.le hL_N200 2).trans_eq
                  (by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.hN_pos.le,
                    show (1:ℝ)/200 * ((2 : ℕ) : ℝ) = (1:ℝ)/100 by norm_num])
              calc 16008 * L ^ 2 ≤ N ^ ((8:ℝ)/100) * N ^ ((1:ℝ)/100) := mul_le_mul hN8 hL2 (by positivity) (by positivity)
                _ = N ^ ((9:ℝ)/100) := by rw [← Real.rpow_add hb.hN_pos, show (8:ℝ)/100 + (1:ℝ)/100 = (9:ℝ)/100 by norm_num]
                _ ≤ 3 * N ^ ((9:ℝ)/100) := by linarith [show 0 ≤ N ^ ((9:ℝ)/100) by positivity]
            calc N ^ ((9:ℝ)/10) * (16008 * L ^ 2) ≤ N ^ ((9:ℝ)/10) * (3 * N ^ ((9:ℝ)/100)) := by gcongr
              _ = 3 * (N ^ ((9:ℝ)/10) * N ^ ((9:ℝ)/100)) := by ring
              _ = 3 * N ^ ((99:ℝ)/100) := by rw [← Real.rpow_add hb.hN_pos, show (9:ℝ)/10 + (9:ℝ)/100 = (99:ℝ)/100 by norm_num]
        _ = 3 * N / (8 * (2001 * N ^ ((1:ℝ)/100)) * L ^ 2) := by
            have hN_sp : N = N ^ ((99:ℝ)/100) * N ^ ((1:ℝ)/100) := by
              rw [← Real.rpow_add hb.hN_pos, show (99:ℝ)/100 + (1:ℝ)/100 = 1 by norm_num, Real.rpow_one]
            have hne : N ^ ((1:ℝ)/100) ≠ 0 := (Real.rpow_pos_of_pos hb.hN_pos _).ne'
            rw [div_eq_div_iff (by positivity) (by positivity)]
            calc 3 * N ^ ((99:ℝ)/100) * (8 * (2001 * N ^ ((1:ℝ)/100)) * L ^ 2)
                = 3 * (N ^ ((99:ℝ)/100) * N ^ ((1:ℝ)/100)) * (16008 * L ^ 2) := by ring
              _ = 3 * N * (16008 * L ^ 2) := by rw [← hN_sp]
        _ ≤ 3 * M / (4 * (l : ℝ) * (2 * M * L ^ 2 / N)) := by
            have heq : 3 * M / (4 * (l : ℝ) * (2 * M * L ^ 2 / N)) = 3 * N / (8 * (l : ℝ) * L ^ 2) := by
              field_simp [hM_pos.ne', hb.hN_pos.ne', hL_pos.ne', hl_pos.ne']; ring
            rw [heq]; gcongr
        _ ≤ Q / (4 * (l : ℝ) * q_max) := by dsimp only [Q]; gcongr
    have heta_inv_le : 1 / etaScaleBlk k ≤ L := by
      have h1 : 1 / etaScaleBlk k ≤ (1 / etaScaleBlk k) ^ 4 := by
        have he1 : 1 ≤ 1 / etaScaleBlk k := by
          unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
        exact le_self_pow₀ he1 (by norm_num)
      refine h1.trans (le_trans ?_ hlog); unfold logThresholdBlk
      rw [one_div, inv_pow, ← one_div]
      have h2 : (1 : ℝ) ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (uCutBlk_ge1 k))) (one_le_pow₀ hkp1)
      exact div_le_div_of_nonneg_right h2 (pow_nonneg (etaScaleBlk_pos k).le 4)
    have hpre_exp : 2 * (8 : ℝ) ^ (l + r) * (1 / t_thr) * (Real.exp 1 * (25 * N)) ^ l * (l : ℝ) ≤ Real.exp (N ^ ((9:ℝ)/10)) := by
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h32 : (32 : ℝ) ≤ Real.exp 4 := by
        have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 4 by norm_num) 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
      have h75 : Real.exp 1 * (25 * N) ≤ Real.exp (5 + L) := by
        rw [Real.exp_add, Real.exp_log hb.hN_pos]
        have he4 : (25 : ℝ) ≤ Real.exp 4 := by linarith
        calc Real.exp 1 * (25 * N) ≤ Real.exp 1 * (Real.exp 4 * N) := by gcongr
          _ = (Real.exp 1 * Real.exp 4) * N := by ring
          _ = Real.exp 5 * N := by rw [← Real.exp_add]; norm_num
      have hsum_le : 1 + L + 4 * ((l + r : ℕ) : ℝ) + (5 + L) * (l : ℝ) + (l : ℝ) ≤ N ^ ((9:ℝ)/10) := by
        have hl1' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
        have hr0' : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have h1 : 1 + L + 4 * ((l + r : ℕ) : ℝ) + (5 + L) * (l : ℝ) + (l : ℝ) ≤ 12006 * L * N ^ ((1:ℝ)/100) := by
          have hlr_ge1 : (1 : ℝ) ≤ (l : ℝ) + (r : ℝ) := by linarith
          have hLR : 1 + L + 4 * ((l : ℝ) + (r : ℝ)) + (5 + L) * (l : ℝ) + (l : ℝ) ≤
              (3 * L) * ((l : ℝ) + (r : ℝ)) := by
            have hA1 : L ≤ L * ((l : ℝ) + (r : ℝ)) := le_mul_of_one_le_right hL_pos.le hlr_ge1
            have hA2 : 4 * ((l : ℝ) + (r : ℝ)) + 6 * (l : ℝ) ≤ L * ((l : ℝ) + (r : ℝ)) - 1 := by
              have h10 : 10 ≤ L - 1 := by linarith
              have := mul_le_mul_of_nonneg_right h10 (by linarith : 0 ≤ (l : ℝ) + (r : ℝ))
              linarith
            have hA3 : L * (l : ℝ) ≤ L * ((l : ℝ) + (r : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
            linarith
          have hlr : (l : ℝ) + (r : ℝ) ≤ 2 * (2001 * N ^ ((1:ℝ)/100)) := by linarith
          have h3 := mul_le_mul_of_nonneg_left hlr (by linarith : 0 ≤ 3 * L)
          push_cast; linarith
        have h12006 : (12006 : ℝ) ≤ N ^ ((88:ℝ)/100) := by
          have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 88/100)
          rw [← Real.exp_mul, show (40000 : ℝ) * (88 / 100) = 35200 by norm_num] at h
          exact (by linarith [Real.add_one_le_exp (35200 : ℝ)] : (12006:ℝ) ≤ Real.exp 35200).trans h
        calc 1 + L + 4 * ((l + r : ℕ) : ℝ) + (5 + L) * (l : ℝ) + (l : ℝ)
            ≤ 12006 * L * N ^ ((1:ℝ)/100) := h1
          _ ≤ N ^ ((88:ℝ)/100) * N ^ ((1:ℝ)/200) * N ^ ((1:ℝ)/100) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h12006 hL_N200 hL_pos.le (Real.rpow_nonneg hb.hN_pos.le _))
                (Real.rpow_nonneg hb.hN_pos.le _)
          _ = N ^ ((179:ℝ)/200) := by
              rw [← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos,
                show (88:ℝ)/100 + (1:ℝ)/200 + (1:ℝ)/100 = (179:ℝ)/200 by norm_num]
          _ ≤ N ^ ((9:ℝ)/10) := Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num)
      calc 2 * (8 : ℝ) ^ (l + r) * (1 / t_thr) * (Real.exp 1 * (25 * N)) ^ l * (l : ℝ)
          ≤ 2 * (8 : ℝ) ^ (l + r) * ((1 / etaScaleBlk k) * (4 : ℝ) ^ (l + r)) * (Real.exp 1 * (25 * N)) ^ l * (l : ℝ) := by gcongr
        _ = 2 * (1 / etaScaleBlk k) * (32 : ℝ) ^ (l + r) * (Real.exp 1 * (25 * N)) ^ l * (l : ℝ) := by
            rw [show (32 : ℝ) ^ (l + r) = (8 : ℝ) ^ (l + r) * (4 : ℝ) ^ (l + r) by rw [← mul_pow]; norm_num]; ring
        _ ≤ Real.exp 1 * Real.exp L * (Real.exp 4) ^ (l + r) * (Real.exp (5 + L)) ^ l * Real.exp (l : ℝ) := by
            have hL_e : 1 / etaScaleBlk k ≤ Real.exp L := heta_inv_le.trans (by linarith [Real.add_one_le_exp L])
            have hl_e : (l : ℝ) ≤ Real.exp (l : ℝ) := by linarith [Real.add_one_le_exp (l : ℝ)]
            have hinv_nn : 0 ≤ 1 / etaScaleBlk k := div_nonneg zero_le_one (etaScaleBlk_pos k).le
            gcongr
        _ = Real.exp (1 + L + 4 * ((l + r : ℕ) : ℝ) + (5 + L) * (l : ℝ) + (l : ℝ)) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            congr 1; ring
        _ ≤ Real.exp (N ^ ((9:ℝ)/10)) := Real.exp_le_exp.mpr hsum_le
    have hB_le1' : B ≤ 1 := by
      dsimp only [B]
      have hrp : N ^ (-(l : ℝ) / 100) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by have := Nat.cast_nonneg (α := ℝ) l; linarith)
      exact (mul_le_of_le_one_right hB_nn hrp).trans hB_le1
    have hneg_e : Real.exp (-Q / (4 * (l : ℝ) * q_max)) ≤ Real.exp (-(N ^ ((9:ℝ)/10))) := by
      exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    have hmul : 2 * (8 : ℝ) ^ (l + r) * (1 / t_thr) * ((Real.exp 1 * (Fintype.card (BlkIdx K) : ℝ)) ^ l *
        ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)))) ≤ 1 := by
      have hp1 : (Real.exp 1 * (Fintype.card (BlkIdx K) : ℝ)) ^ l ≤ (Real.exp 1 * (25 * N)) ^ l :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hcard_idx (Real.exp_pos 1).le) l
      have hp2 : (l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)) ≤ (l : ℝ) * Real.exp (-(N ^ ((9:ℝ)/10))) :=
        mul_le_mul_of_nonneg_left hneg_e (Nat.cast_nonneg l)
      have hp12 := mul_le_mul hp1 hp2 (by positivity) (by positivity)
      have hpre_nn : 0 ≤ 2 * (8 : ℝ) ^ (l + r) * (1 / t_thr) := by positivity
      calc 2 * (8 : ℝ) ^ (l + r) * (1 / t_thr) * ((Real.exp 1 * (Fintype.card (BlkIdx K) : ℝ)) ^ l *
              ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max))))
          ≤ 2 * (8 : ℝ) ^ (l + r) * (1 / t_thr) * ((Real.exp 1 * (25 * N)) ^ l *
              ((l : ℝ) * Real.exp (-(N ^ ((9:ℝ)/10))))) := mul_le_mul_of_nonneg_left hp12 hpre_nn
        _ = (2 * (8 : ℝ) ^ (l + r) * (1 / t_thr) * (Real.exp 1 * (25 * N)) ^ l * (l : ℝ)) *
              Real.exp (-(N ^ ((9:ℝ)/10))) := by ring
        _ ≤ Real.exp (N ^ ((9:ℝ)/10)) * Real.exp (-(N ^ ((9:ℝ)/10))) :=
            mul_le_mul_of_nonneg_right hpre_exp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : B * ((Real.exp 1 * (Fintype.card (BlkIdx K) : ℝ)) ^ l *
        ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)))) ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) * t_thr := by
      have h8 : (8 : ℝ) ^ (l + r) * (1 / 8 : ℝ) ^ (l + r) = 1 := by rw [← mul_pow]; norm_num
      have hrest_nn : 0 ≤ (Real.exp 1 * (Fintype.card (BlkIdx K) : ℝ)) ^ l *
          ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max))) := by positivity
      have hfac : ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) * t_thr) * (2 * (8 : ℝ) ^ (l + r) * (1 / t_thr)) = 1 := by
        calc ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) * t_thr) * (2 * (8 : ℝ) ^ (l + r) * (1 / t_thr))
            = ((8 : ℝ) ^ (l + r) * (1 / 8 : ℝ) ^ (l + r)) * (t_thr * (1 / t_thr)) := by ring
          _ = 1 * 1 := by rw [h8, mul_one_div_cancel ht_pos.ne']
          _ = 1 := mul_one 1
      have hmid : (Real.exp 1 * (Fintype.card (BlkIdx K) : ℝ)) ^ l *
          ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max))) ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) * t_thr :=
        calc _ = 1 * ((Real.exp 1 * (Fintype.card (BlkIdx K) : ℝ)) ^ l *
                  ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)))) := (one_mul _).symm
          _ = (((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) * t_thr) * (2 * (8 : ℝ) ^ (l + r) * (1 / t_thr))) *
                ((Real.exp 1 * (Fintype.card (BlkIdx K) : ℝ)) ^ l *
                  ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max)))) := by rw [hfac]
          _ = ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) * t_thr) *
                (2 * (8 : ℝ) ^ (l + r) * (1 / t_thr) * ((Real.exp 1 * (Fintype.card (BlkIdx K) : ℝ)) ^ l *
                  ((l : ℝ) * Real.exp (-Q / (4 * (l : ℝ) * q_max))))) := by ring
          _ ≤ ((1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) * t_thr) * 1 := mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = _ := mul_one _
      exact (mul_le_of_le_one_left hrest_nn hB_le1').trans hmid
    exact h1
  have hratio : lpNorm (qBlk K k) m_lp (fun ω => ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      c J * ∏ e ∈ J, etaE (qBlk K k) e ω) / t_thr ≤ (1 / 8 : ℝ) ^ (l + r) := by
    rw [div_le_iff₀ ht_pos]; rw [mul_add] at hbc; linarith
  refine (lpNorm_markov hqb.hq01 hmlp_pos _ ht_pos).trans ?_
  calc _ ≤ ((1 / 8 : ℝ) ^ (l + r)) ^ (2 * m_lp) := pow_le_pow_left₀ (div_nonneg (lpNorm_nonneg hqb.hq01 m_lp _) ht_pos.le) hratio _
    _ = ((1 / 8 : ℝ) ^ (2 * m_lp)) ^ (l + r) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (Real.exp (-2 * (2 * m_lp : ℝ))) ^ (l + r) := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have h8e : (1 / 8 : ℝ) ≤ Real.exp (-2) := by
          rw [Real.exp_neg, one_div]; refine inv_anti₀ (Real.exp_pos 2) ?_
          calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 2
            _ ≤ 8 := by norm_num
        exact (pow_le_pow_left₀ (by norm_num) h8e (2 * m_lp)).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
    _ ≤ (Real.exp (-8 * L)) ^ (l + r) :=
        pow_le_pow_left₀ (by positivity) (Real.exp_le_exp.mpr (by linarith)) _
    _ = N ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hb.hN_pos]; congr 1; ring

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
private lemma blk_ratio_AB {K k l r : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hl1 : 1 ≤ l) (hAB : C2Blk * (k + 1) ≤ l ∨ 1 ≤ r) :
    (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ (-(r : ℝ) / 2) *
      (217 * Real.sqrt (((k + 1 : ℕ) : ℝ) / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l /
      (etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)) ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (l + r) := by
  have hb := aBox_bounds hK
  set L : ℝ := Real.log ((K ^ 2 : ℕ) : ℝ)
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hL_ge : 40000 ≤ L := hb.hlogN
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

/-- Helper: `elemSymR` bound `≤ L^(-r/2)` for `J.card ≤ D0Blk K k`. -/
private lemma elemSymR_L_half_le (hRH : RiemannHypothesis) {K k r : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    {J : Finset (BlkIdx K)} (hJ : J.card ≤ D0Blk K k) :
    |elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r| ≤
      (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ (-(r : ℝ) / 2) := by
  by_cases hr0 : r = 0
  · subst hr0; simp [elemSymR]
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  have hL_pos : 0 < L := by linarith [hb.hlogN]
  have hkp1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
  have hkp_L : ((k + 1 : ℕ) : ℝ) ≤ L := by
    have h1 := hk_big_of_log_ge hlog
    by_contra hgt; push Not at hgt
    have : L ^ 3 < ((k + 1 : ℕ) : ℝ) ^ 3 := pow_lt_pow_left₀ hgt hL_pos.le (by norm_num)
    have : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((k + 1 : ℕ) : ℝ) ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    linarith [show ((k + 1 : ℕ) : ℝ) ^ 52 ≤ 10 ^ 100 * ((k + 1 : ℕ) : ℝ) ^ 52 by linarith [show 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 52 by positivity]]
  have hes := elemSym_blk_bounds hRH hK hkp_L hJ (by omega : 1 ≤ r)
  have h1 : |elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r| ≤ (Real.exp 2 / N ^ ((5:ℝ)/4)) ^ r := by
    have h := hes.hs1; rwa [elemSym_one_eq_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  have hbase : Real.exp 2 / N ^ ((5:ℝ)/4) ≤ L ^ (-(1:ℝ)/2) := by
    have he2 : Real.exp 2 ≤ 10 := by
      calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 2
        _ ≤ 10 := by norm_num
    have hL_le : L ≤ N := by linarith [Real.log_le_sub_one_of_pos hb.hN_pos]
    have h10 : (10 : ℝ) ≤ N ^ ((1:ℝ)/4) := by
      have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/4)
      rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 4) = 10000 by norm_num] at h
      exact (by linarith [Real.add_one_le_exp (10000 : ℝ)] : (10:ℝ) ≤ Real.exp 10000).trans h
    rw [show L ^ (-(1:ℝ)/2) = (Real.sqrt L)⁻¹ by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hL_pos.le]; congr 1; ring]
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hb.hN_pos _)]
    calc Real.exp 2 ≤ 10 := he2
      _ ≤ N ^ ((1:ℝ)/4) := h10
      _ = (N ^ ((1:ℝ)/2))⁻¹ * N ^ ((3:ℝ)/4) := by
          rw [← Real.rpow_neg hb.hN_pos.le, ← Real.rpow_add hb.hN_pos]
          exact congrArg (N ^ ·) (by norm_num)
      _ ≤ (Real.sqrt L)⁻¹ * N ^ ((5:ℝ)/4) := by
          rw [Real.sqrt_eq_rpow]
          have hL12 : L ^ ((1:ℝ)/2) ≤ N ^ ((1:ℝ)/2) := Real.rpow_le_rpow hL_pos.le hL_le (by norm_num)
          exact mul_le_mul (inv_anti₀ (by positivity) hL12) (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num)) (by positivity) (by positivity)
  exact h1.trans ((pow_le_pow_left₀ (by positivity) hbase r).trans_eq (by
    rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hL_pos.le]; congr 1; ring))

/-- Probability bound for the linear chaos event `E5` (`≤ 1/10`). -/
lemma blk_E5_prob_le (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    probE (qBlk K k) (fun ω =>
      ∑ l ∈ Finset.Ico 1 (D0Blk K k), ∑ r ∈ Finset.range (D0Blk K k - l),
        if tLinBlk k l r ≤
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (N ^ (-(l : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) *
              (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)) *
              elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r)) *
            ∏ e ∈ J, etaE (qBlk K k) e ω|
        then 1 else 0) ≤ 1 / 10 := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  set D0 : ℕ := D0Blk K k
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hkp_L : kp ≤ L := by
    have h1 := hk_big_of_log_ge hlog
    by_contra hgt; push Not at hgt
    have : L ^ 3 < kp ^ 3 := pow_lt_pow_left₀ hgt hL_pos.le (by norm_num)
    have : kp ^ 3 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    linarith [show kp ^ 52 ≤ 10 ^ 100 * kp ^ 52 by linarith [show 0 ≤ kp ^ 52 by positivity]]
  have hqb := q_bounds hRH hK hkp_L
  have hbb := blk_basic_bounds hK
  have he0 : 0 < etaScaleBlk k := etaScaleBlk_pos k
  have he1 : 1 ≤ 1 / etaScaleBlk k := by
    unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  let cLin : ℕ → ℕ → Finset (BlkIdx K) → ℝ := fun l r J =>
    N ^ (-(l : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) *
      (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)) *
      elemSymR (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r)
  have hpt_AB : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l), C2Blk * (k + 1) ≤ l ∨ 1 ≤ r →
      probE (qBlk K k) (fun ω =>
        if tLinBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l r J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤ N ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ)) := by
    intro l hl r hr hAB
    have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
    have hlD : l ≤ D0 := (Finset.mem_Ico.mp hl).2.le
    have hrD : r ≤ D0 := by have := Finset.mem_range.mp hr; omega
    have ht_eq : tLinBlk k l r = etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r) := by
      unfold tLinBlk; rw [ite_eq_right (by rintro ⟨h1, h2⟩; rcases hAB with h | h <;> omega)]
    rw [ht_eq]
    refine blk_balanced_tail hRH hK hlog hl1 hlD hrD
      (B_eff := L ^ (-(r : ℝ) / 2)) (t_thr := etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r))
      (Real.rpow_nonneg hL_pos.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ L by linarith) (by have := Nat.cast_nonneg (α := ℝ) r; linarith : -(r : ℝ) / 2 ≤ 0))
      (by positivity)
      (by
        have h4 : (1 / 4 : ℝ) ^ (l + r) * (4 : ℝ) ^ (l + r) = 1 := by rw [← mul_pow]; norm_num
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) he0]
        exact le_of_eq (calc 1 * etaScaleBlk k = etaScaleBlk k := one_mul _
          _ = etaScaleBlk k * ((1 / 4 : ℝ) ^ (l + r) * (4 : ℝ) ^ (l + r)) := by rw [h4, mul_one]
          _ = (4 : ℝ) ^ (l + r) * (etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)) := by ring))
      (blk_ratio_AB hK hlog hl1 hAB) (cLin l r) fun J hJ => ?_
    have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
    have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
        _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
    have hrat : N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ) ≤ 1 := (div_le_one (lt_of_lt_of_le (pow_pos hb.hN_pos l) hprod_m)).mpr hprod_m
    have hsgn : |∏ e ∈ J, sgnBlk K e| = 1 := by rw [Finset.abs_prod]; exact Finset.prod_eq_one fun e _ => hbb.2.1 e
    have hes := elemSymR_L_half_le hRH hK hlog (hJc.le.trans hlD) (r := r)
    dsimp only [cLin]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb.hN_pos _), hsgn, one_mul,
      abs_of_pos (div_pos (pow_pos hb.hN_pos l) (lt_of_lt_of_le (pow_pos hb.hN_pos l) hprod_m))]
    calc N ^ (-(l:ℝ)/100) * (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ) * |elemSymR _ _ _ _ r|)
        ≤ N ^ (-(l:ℝ)/100) * (1 * L ^ (-(r:ℝ)/2)) := by gcongr
      _ = L ^ (-(r:ℝ)/2) * N ^ (-(l:ℝ)/100) := by ring
  have hpt_C : ∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)),
      probE (qBlk K k) (fun ω =>
        if tLinBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l 0 J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤
        1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) := by
    intro l hl
    have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
    have hl_lt : l < C2Blk * (k + 1) := (Finset.mem_Ico.mp hl).2
    have horth : probE (qBlk K k) (fun ω => (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
        cLin l 0 J * ∏ e ∈ J, etaE (qBlk K k) e ω) ^ 2) ≤ 3 * kp / L := by
      have hexp : ∀ ω, (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, cLin l 0 J * ∏ e ∈ J, etaE (qBlk K k) e ω) ^ 2 =
          ∑ J1 ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, ∑ J2 ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (cLin l 0 J1 * cLin l 0 J2) * ((∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) := fun ω => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hexp, probE_sum, probE_const_mul]
      calc _ ≤ ∑ J1 ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, N ^ (-(l : ℝ) / 50) * ∏ e ∈ J1, qBlk K k e := by
            refine Finset.sum_le_sum fun J1 hJ1 => ?_
            rw [Finset.sum_eq_single J1 (fun J2 _ hne => by
              have hex : ∃ e0, (e0 ∈ J1 ∧ e0 ∉ J2) ∨ (e0 ∈ J2 ∧ e0 ∉ J1) := by
                by_contra hc; push Not at hc
                have hsub1 : J1 ⊆ J2 := fun e h => (hc e).1 h
                have hsub2 : J2 ⊆ J1 := fun e h => (hc e).2 h
                exact hne (Finset.Subset.antisymm hsub1 hsub2).symm
              obtain ⟨e0, h1 | h2⟩ := hex
              · have hr : (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) =
                    fun ω => ((∏ e ∈ J1.erase e0, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) * etaE (qBlk K k) e0 ω := by
                  funext ω; rw [← Finset.mul_prod_erase J1 _ h1.1]; ring
                rw [hr, probE_mul_eta_eq_zero _ e0 _ fun ω b => by
                  congr 1 <;> refine Finset.prod_congr rfl fun e he => by
                    have hne' : e ≠ e0 := by first | exact (Finset.mem_erase.mp he).1 | exact fun heq => h1.2 (heq ▸ he)
                    simp only [etaE, Function.update, hne', dite_false], mul_zero]
              · have hr : (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2, etaE (qBlk K k) e ω)) =
                    fun ω => ((∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J2.erase e0, etaE (qBlk K k) e ω)) * etaE (qBlk K k) e0 ω := by
                  funext ω; rw [← Finset.mul_prod_erase J2 _ h2.1]; ring
                rw [hr, probE_mul_eta_eq_zero _ e0 _ fun ω b => by
                  congr 1 <;> refine Finset.prod_congr rfl fun e he => by
                    have hne' : e ≠ e0 := by first | exact (Finset.mem_erase.mp he).1 | exact fun heq => h2.2 (heq ▸ he)
                    simp only [etaE, Function.update, hne', dite_false], mul_zero])
              (fun h => absurd hJ1 h)]
            have hfeq : (fun ω => (∏ e ∈ J1, etaE (qBlk K k) e ω) * (∏ e ∈ J1, etaE (qBlk K k) e ω)) =
                fun ω => ∏ e : BlkIdx K, (if e ∈ J1 then ((if ω e then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1) := by
              funext ω; rw [← Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
              exact Finset.prod_congr rfl fun e _ => by dsimp only [etaE]; ring
            rw [hfeq, probE_prod_indep (qBlk K k) (fun e b => if e ∈ J1 then ((if b then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1)]
            have hfac : ∀ e : BlkIdx K,
                (qBlk K k e * (if e ∈ J1 then ((if true then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1) +
                 (1 - qBlk K k e) * (if e ∈ J1 then ((if false then (1:ℝ) else 0) - qBlk K k e) ^ 2 else 1)) =
                if e ∈ J1 then qBlk K k e * (1 - qBlk K k e) else 1 := fun e => by
              by_cases he : e ∈ J1
              · simp [he]; ring
              · simp [he]
            rw [Finset.prod_congr rfl fun e _ => hfac e, Finset.prod_ite_mem, Finset.univ_inter]
            have hJc : J1.card = l := (Finset.mem_powersetCard.mp hJ1).2
            have hprod_m : N ^ l ≤ ((J1.prod (mBlk K) : ℕ) : ℝ) := by
              rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J1, N := by rw [Finset.prod_const, hJc]
                _ ≤ ∏ e ∈ J1, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
            have hc2 : (cLin l 0 J1) ^ 2 ≤ N ^ (-(l : ℝ) / 50) := by
              dsimp only [cLin]; simp only [elemSymR, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, mul_one]
              rw [← sq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb.hN_pos _),
                Finset.abs_prod, Finset.prod_eq_one fun e _ => hbb.2.1 e, one_mul,
                abs_of_pos (div_pos (pow_pos hb.hN_pos l) (lt_of_lt_of_le (pow_pos hb.hN_pos l) hprod_m))]
              have hrat : N ^ l / ((J1.prod (mBlk K) : ℕ) : ℝ) ≤ 1 := (div_le_one (lt_of_lt_of_le (pow_pos hb.hN_pos l) hprod_m)).mpr hprod_m
              calc _ ≤ (N ^ (-(l:ℝ)/100) * 1) ^ 2 := by gcongr
                _ = N ^ (-(l:ℝ)/50) := by rw [mul_one, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.hN_pos.le]; congr 1; ring
            rw [← sq]; exact mul_le_mul hc2 (Finset.prod_le_prod₀ (fun e _ => mul_nonneg (hqb.hq01 e).1 (by linarith [(hqb.hq01 e).2]))
              fun e _ => by nlinarith [(hqb.hq01 e).1, (hqb.hq01 e).2])
              (Finset.prod_nonneg fun e _ => mul_nonneg (hqb.hq01 e).1 (by linarith [(hqb.hq01 e).2])) (Real.rpow_nonneg hb.hN_pos.le _)
        _ = N ^ (-(l : ℝ) / 50) * ∑ J1 ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l, ∏ e ∈ J1, qBlk K k e := (Finset.mul_sum _ _ _).symm
        _ ≤ N ^ (-(l : ℝ) / 50) * ((3 * kp * N ^ ((1:ℝ)/50) / L) ^ l / (l.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left ((sum_prod_le_pow_div_fact Finset.univ (qBlk K k) (fun e => (hqb.hq01 e).1) l).trans
              (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun e _ => (hqb.hq01 e).1)
                (hqb.hsum_all.trans ((mul_le_mul_of_nonneg_left hqb.hM_le (by norm_num)).trans_eq (by ring))) l) (by positivity))) (by positivity)
        _ = (3 * kp / L) ^ l / (l.factorial : ℝ) := by
            have hpw : N ^ (-(l : ℝ) / 50) * (N ^ ((1:ℝ)/50)) ^ l = 1 := by
              rw [← Real.rpow_natCast _ l, ← Real.rpow_mul hb.hN_pos.le, ← Real.rpow_add hb.hN_pos]
              convert Real.rpow_zero N; ring
            rw [show 3 * kp * N ^ ((1:ℝ)/50) / L = (3 * kp / L) * N ^ ((1:ℝ)/50) by ring, mul_pow,
              mul_div_assoc', ← mul_assoc, mul_comm (N ^ (-(l:ℝ)/50)), mul_assoc, hpw, mul_one]
        _ ≤ 3 * kp / L := by
            have h3kp : 3 * kp / L ≤ 1 := by
              rw [div_le_one hL_pos]
              have h1 := hk_big_of_log_ge hlog
              by_contra hgt; push Not at hgt
              have : L ^ 3 < (3 * kp) ^ 3 := pow_lt_pow_left₀ hgt hL_pos.le (by norm_num)
              have : (3 * kp) ^ 3 ≤ 27 * kp ^ 52 := by
                rw [mul_pow]; exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hkp1 (by norm_num)) (pow_nonneg (by linarith) 3) (by norm_num)
              linarith [show 27 * kp ^ 52 ≤ 10 ^ 100 * kp ^ 52 by linarith [show 0 ≤ kp ^ 52 by positivity]]
            exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos l)).trans (pow_le_of_le_one (by positivity) h3kp (Nat.ne_of_gt hl1))
    have ht_eq : tLinBlk k l 0 = etaScaleBlk k / (2 * uCutBlk k) * (1 / 4 : ℝ) ^ l := by
      unfold tLinBlk; exact ite_eq_left ⟨hl_lt, rfl⟩
    have ht_pos : 0 < tLinBlk k l 0 := by rw [ht_eq]; have := uCutBlk_ge1 k; positivity
    have hmk : probE (qBlk K k) (fun ω =>
        if tLinBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l 0 J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤
        probE (qBlk K k) (fun ω => (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l 0 J * ∏ e ∈ J, etaE (qBlk K k) e ω) ^ 2) / (tLinBlk k l 0) ^ 2 := by
      refine (probE_mono hqb.hq01 fun ω => ?_).trans (probE_markov hqb.hq01 (fun _ => sq_nonneg _) (sq_pos_of_pos ht_pos))
      by_cases h1 : tLinBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l 0 J * ∏ e ∈ J, etaE (qBlk K k) e ω|
      · have h2 : (tLinBlk k l 0) ^ 2 ≤ (∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            cLin l 0 J * ∏ e ∈ J, etaE (qBlk K k) e ω) ^ 2 := by
          conv_rhs => rw [← sq_abs]
          exact pow_le_pow_left₀ ht_pos.le h1 2
        rw [ite_eq_left h1, ite_eq_left h2]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num
    refine (hmk.trans (div_le_div_of_nonneg_right horth (sq_nonneg _))).trans ?_
    have h16l : (16 : ℝ) ^ l ≤ uCutBlk k := by
      have h1 : (16 : ℝ) ^ l ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have he_le1 : etaScaleBlk k ≤ 1 := by
        unfold etaScaleBlk; rw [div_le_one (by positivity)]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
      have huc : (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k ≤ uCutBlk k := by
        rw [uCutBlk_eq]; exact le_self_pow₀ (by
          calc (1:ℝ) ≤ (16:ℝ)^(C2Blk*(k+1)+1) * u1Blk k * (1/etaScaleBlk k) :=
                one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (u1Blk_ge1 k)) he1
            _ = _ := by ring) (by norm_num)
      calc (16 : ℝ) ^ l ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * 1 := by linarith
        _ ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k := by gcongr; exact u1Blk_ge1 k
        _ ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k := le_div_self (by have := u1Blk_ge1 k; positivity) he0 he_le1
        _ ≤ uCutBlk k := huc
    rw [ht_eq, mul_pow, div_pow, show ((1 / 4 : ℝ) ^ l) ^ 2 = (1 / 16 : ℝ) ^ l by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    have h16 : (1 / 16 : ℝ) ^ l * (16 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
    have hrew : (3 * kp / L) / ((etaScaleBlk k) ^ 2 / (2 * uCutBlk k) ^ 2 * (1 / 16 : ℝ) ^ l) =
        12 * kp * (uCutBlk k) ^ 2 * (16 : ℝ) ^ l / ((etaScaleBlk k) ^ 2 * L) := by
      have h16inv : ((1 / 16 : ℝ) ^ l)⁻¹ = (16 : ℝ) ^ l := inv_eq_of_mul_eq_one_right h16
      rw [div_eq_mul_inv, mul_inv, h16inv, inv_div]
      ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by unfold C2Blk; positivity)]
    have hC2 : ((C2Blk * (k + 1) : ℕ) : ℝ) = (10 : ℝ) ^ 8 * kp := by unfold C2Blk; dsimp only [kp]; push_cast; ring
    rw [hC2]
    have hmul_L := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (etaScaleBlk k) ^ 2 by positivity)
    have hcancel : (etaScaleBlk k) ^ 2 * logThresholdBlk k =
        (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 2 := by
      unfold logThresholdBlk; field_simp [he0.ne']; ring
    rw [hcancel] at hmul_L
    have hu3 : (uCutBlk k) ^ 2 * (16 : ℝ) ^ l ≤ (uCutBlk k) ^ 4 := by
      calc _ ≤ (uCutBlk k) ^ 2 * uCutBlk k := by gcongr
        _ = (uCutBlk k) ^ 3 := by ring
        _ ≤ (uCutBlk k) ^ 4 := pow_le_pow_right₀ (uCutBlk_ge1 k) (by norm_num)
    calc 12 * kp * (uCutBlk k) ^ 2 * (16 : ℝ) ^ l * (20 * ((10 : ℝ) ^ 8 * kp))
        = (240 * (10 : ℝ) ^ 8) * ((uCutBlk k) ^ 2 * (16 : ℝ) ^ l) * kp ^ 2 * 1 := by ring
      _ ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 2 := by
          have : kp ^ 2 ≤ kp ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
          have : (1 : ℝ) ≤ (1 / etaScaleBlk k) ^ 2 := one_le_pow₀ he1
          gcongr; norm_num
      _ ≤ (etaScaleBlk k) ^ 2 * L := hmul_L
      _ = 1 * ((etaScaleBlk k) ^ 2 * L) := (one_mul _).symm
  -- Sum over all (l, r): Cases A, B give ≤ 4 * N^(-8) ≤ 1/20; Case C gives ≤ 1/20
  dsimp only
  rw [probE_sum]
  have hsplit : ∑ l ∈ Finset.Ico 1 D0, probE (qBlk K k) (fun ω => ∑ r ∈ Finset.range (D0 - l),
        if tLinBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l r J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤
      (∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(8 : ℝ))) ^ (l + r)) +
      (∑ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ))) := by
    rw [show (∑ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ))) =
      ∑ l ∈ Finset.Ico 1 D0, if l < C2Blk * (k + 1) then 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) else 0 by
        rw [← Finset.sum_filter]; symm
        refine Finset.sum_subset (fun l hl => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hl).1 |> Finset.mem_Ico.mp |>.1, (Finset.mem_filter.mp hl).2⟩) fun l hl hnl => by
          exfalso; have hlD : l < D0 := by
            have hD0_ge : 2000 * N ^ ((1:ℝ)/200) ≤ (D0 : ℝ) := by
              have hraw : 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) ≤ (D0 : ℝ) := Nat.le_ceil _
              have h2L : 2 * L ≤ N ^ ((1:ℝ)/200) := by
                have hl := log_pow_le_rpow hb.hN_ge1 (k := 1) (by norm_num) (α := 1/400) (by norm_num)
                simp only [pow_one, Nat.cast_one] at hl
                have h800 : (800 : ℝ) ≤ N ^ ((1:ℝ)/400) := by
                  have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/400)
                  rw [← Real.exp_mul] at h
                  have h8e : (800 : ℝ) ≤ Real.exp (40000 * (1 / 400)) := by
                    calc (800 : ℝ) ≤ 2 ^ 10 := by norm_num
                      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
                      _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
                      _ ≤ Real.exp (40000 * (1 / 400)) := Real.exp_le_exp.mpr (by norm_num)
                  exact h8e.trans h
                calc 2 * L ≤ 800 * N ^ ((1:ℝ)/400) := by linarith
                  _ ≤ N ^ ((1:ℝ)/400) * N ^ ((1:ℝ)/400) := mul_le_mul_of_nonneg_right h800 (Real.rpow_nonneg hb.hN_pos.le _)
                  _ = N ^ ((1:ℝ)/200) := by
                      rw [← Real.rpow_add hb.hN_pos]; exact congrArg (N ^ ·) (by norm_num)
              have hM_lb : N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/200) ≤ (MBlk K k : ℝ) := by
                have hNsp : N ^ ((1:ℝ)/50) = N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/100) := by
                  rw [← Real.rpow_add hb.hN_pos]; exact congrArg (N ^ ·) (by norm_num)
                calc N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/200)
                    ≤ N ^ ((1:ℝ)/100) * (N ^ ((1:ℝ)/100) / (2 * L)) :=
                      mul_le_mul_of_nonneg_left ((le_div_iff₀ (by linarith [hb.hlogN] : 0 < 2 * L)).mpr
                        (calc N ^ ((1:ℝ)/200) * (2 * L) ≤ N ^ ((1:ℝ)/200) * N ^ ((1:ℝ)/200) :=
                              mul_le_mul_of_nonneg_left h2L (Real.rpow_nonneg hb.hN_pos.le _)
                          _ = N ^ ((1:ℝ)/100) := by
                              rw [← Real.rpow_add hb.hN_pos]; exact congrArg (N ^ ·) (by norm_num)))
                        (Real.rpow_nonneg hb.hN_pos.le _)
                  _ = 1 * N ^ ((1:ℝ)/50) / (2 * L) := by rw [one_mul, hNsp]; ring
                  _ ≤ kp * N ^ ((1:ℝ)/50) / (2 * L) := by gcongr
                  _ ≤ (MBlk K k : ℝ) := hqb.hM_lo
              have h1 : 2000 * N ^ ((1:ℝ)/200) ≤ 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) := by
                rw [le_div_iff₀ (Real.rpow_pos_of_pos hb.hN_pos _)]
                linarith [mul_le_mul_of_nonneg_left hM_lb (by norm_num : (0:ℝ) ≤ 2000)]
              exact h1.trans hraw
            have hC2_le : ((C2Blk * (k + 1) : ℕ) : ℝ) ≤ L := by
              have h1 := hk_big_of_log_ge hlog
              have hL_ge' : (10 : ℝ) ^ 50 * kp ^ 52 ≤ L := by
                refine le_trans ?_ hlog; unfold logThresholdBlk
                rw [show (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 / etaScaleBlk k ^ 4 =
                  (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 * (1 / etaScaleBlk k) ^ 4 by rw [one_div, inv_pow, div_eq_mul_inv]]
                have hu : 1 ≤ (uCutBlk k) ^ 4 := one_le_pow₀ (uCutBlk_ge1 k)
                have he4 : 1 ≤ (1 / etaScaleBlk k) ^ 4 := one_le_pow₀ he1
                have hA : (10 : ℝ) ^ 50 * kp ^ 52 ≤ (10 : ℝ) ^ 50 * (uCutBlk k) ^ 4 * kp ^ 52 := by
                  have hkp_nn : (0 : ℝ) ≤ kp := by linarith
                  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 10 ^ 50) hu) (pow_nonneg hkp_nn 52)
                exact hA.trans (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith [uCutBlk_ge1 k]) 4)) (pow_nonneg (by linarith : (0:ℝ) ≤ kp) 52)) he4)
              have hC2 : ((C2Blk * (k + 1) : ℕ) : ℝ) = (10 : ℝ) ^ 8 * kp := by unfold C2Blk; dsimp only [kp]; push_cast; ring
              rw [hC2]
              exact (mul_le_mul (by norm_num : (10 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 50) (le_self_pow₀ hkp1 (by norm_num))
                (by linarith) (by norm_num)).trans hL_ge'
            have hL_N := blk_L_le_N200 hb.hN_exp
            have hlt : ((l : ℝ)) < (D0 : ℝ) := by
              calc (l : ℝ) < ((C2Blk * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hl).2
                _ ≤ L := hC2_le
                _ ≤ N ^ ((1:ℝ)/200) := hL_N
                _ ≤ 2000 * N ^ ((1:ℝ)/200) := by linarith [show 0 ≤ N ^ ((1:ℝ)/200) by positivity]
                _ ≤ (D0 : ℝ) := hD0_ge
            exact_mod_cast hlt
          exact hnl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl).1, hlD⟩, (Finset.mem_Ico.mp hl).2⟩)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [probE_sum]
    have hlD : l < D0 := (Finset.mem_Ico.mp hl).2
    have hsum_r : ∑ r ∈ Finset.range (D0 - l), probE (qBlk K k) (fun ω =>
        if tLinBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          cLin l r J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤
        (∑ r ∈ Finset.range (D0 - l), (N ^ (-(8 : ℝ))) ^ (l + r)) +
        (if l < C2Blk * (k + 1) then 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) else 0) := by
      have h0m : 0 ∈ Finset.range (D0 - l) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0m]
      have hr0_bd : probE (qBlk K k) (fun ω =>
          if tLinBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            cLin l 0 J * ∏ e ∈ J, etaE (qBlk K k) e ω| then 1 else 0) ≤
          (N ^ (-(8 : ℝ))) ^ (l + 0) + (if l < C2Blk * (k + 1) then 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) else 0) := by
        by_cases hl_lt : l < C2Blk * (k + 1)
        · rw [ite_eq_left hl_lt]
          linarith [hpt_C l (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl).1, hl_lt⟩), show 0 ≤ (N ^ (-(8:ℝ))) ^ (l + 0) by positivity]
        · rw [ite_eq_right hl_lt, add_zero]
          exact (hpt_AB l hl 0 h0m (Or.inl (by omega))).trans_eq (by rw [← Real.rpow_natCast _ (l + 0), ← Real.rpow_mul hb.hN_pos.le])
      have hrest : ∑ r ∈ (Finset.range (D0 - l)).erase 0, probE (qBlk K k) _ ≤
          ∑ r ∈ (Finset.range (D0 - l)).erase 0, (N ^ (-(8 : ℝ))) ^ (l + r) :=
        Finset.sum_le_sum fun r hr =>
          (hpt_AB l hl r (Finset.mem_erase.mp hr).2 (Or.inr (by have := (Finset.mem_erase.mp hr).1; omega))).trans_eq
            (by rw [← Real.rpow_natCast _ (l + r), ← Real.rpow_mul hb.hN_pos.le])
      have hsp := Finset.add_sum_erase (Finset.range (D0 - l)) (fun r => (N ^ (-(8 : ℝ))) ^ (l + r)) h0m
      linarith
    exact hsum_r
  refine hsplit.trans ?_
  have hN8 : N ^ (-(8 : ℝ)) ≤ 1 / 80 := by
    rw [Real.rpow_neg hb.hN_pos.le, one_div (80 : ℝ)]
    exact inv_anti₀ (by norm_num) (by
      have h80 : (80 : ℝ) ≤ N := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
      exact h80.trans ((Real.rpow_one N).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num : (1:ℝ) ≤ 8))))
  have hA_bd : ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(8 : ℝ))) ^ (l + r) ≤ 1 / 20 :=
    (double_sum_geom_le (by positivity) (by linarith) D0).trans (by linarith)
  have hC_bd : ∑ _l ∈ Finset.Ico 1 (C2Blk * (k + 1)), 1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ)) ≤ 1 / 20 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hc : ((C2Blk * (k + 1) - 1 : ℕ) : ℝ) ≤ ((C2Blk * (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ 1
    have hpos : (0 : ℝ) < ((C2Blk * (k + 1) : ℕ) : ℝ) := by unfold C2Blk; positivity
    calc _ ≤ ((C2Blk * (k + 1) : ℕ) : ℝ) * (1 / (20 * ((C2Blk * (k + 1) : ℕ) : ℝ))) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 / 20 := by field_simp [hpos.ne']
  linarith

set_option maxHeartbeats 600000 in
/-- Probability bound for the `E6` big part (Cases A, B, and C1: `n ≥ uCutBlk * N^l`) (`≤ 1/20`). -/
lemma blk_E6_big_prob_le (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    probE (qBlk K k) (fun ω =>
      ∑ l ∈ Finset.Ico 1 (D0Blk K k), ∑ r ∈ Finset.range (D0Blk K k - l),
        ∑ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r) + 1)⌋₊,
          if (C2Blk * (k + 1) ≤ l ∨ 1 ≤ r ∨ uCutBlk k * N ^ l ≤ (n : ℝ)) ∧
            tIntBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
              ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
                R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
              ∏ e ∈ J, etaE (qBlk K k) e ω|
          then 1 else 0) ≤ 1 / 20 := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set L : ℝ := Real.log N
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  set D0 : ℕ := D0Blk K k
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hbb := blk_basic_bounds hK
  have he0 : 0 < etaScaleBlk k := etaScaleBlk_pos k
  have he1 : 1 ≤ 1 / etaScaleBlk k := by
    unfold etaScaleBlk; rw [one_div, one_div, inv_inv]; have : (1:ℝ) ≤ (2:ℝ)^(k+2) := one_le_pow₀ (by norm_num); linarith
  have hhk : 10 ^ 100 * kp ^ 52 ≤ L ^ 3 := hk_big_of_log_ge hlog
  let cInt : ℕ → ℕ → ℕ → Finset (BlkIdx K) → ℝ := fun l r n J =>
    (n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
      R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))
  have hpt : ∀ l ∈ Finset.Ico 1 D0, ∀ r ∈ Finset.range (D0 - l), ∀ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r) + 1)⌋₊,
      probE (qBlk K k) (fun ω =>
        if (C2Blk * (k + 1) ≤ l ∨ 1 ≤ r ∨ uCutBlk k * N ^ l ≤ (n : ℝ)) ∧
          tIntBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            cInt l r n J * ∏ e ∈ J, etaE (qBlk K k) e ω|
        then 1 else 0) ≤ N ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ)) := fun l hl r hr n hn => by
    by_cases hcond : C2Blk * (k + 1) ≤ l ∨ 1 ≤ r ∨ uCutBlk k * N ^ l ≤ (n : ℝ)
    · simp only [hcond, true_and]
      have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
      have hlD : l ≤ D0 := (Finset.mem_Ico.mp hl).2.le
      have hrD : r ≤ D0 := by have := Finset.mem_range.mp hr; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have ht_inv : 1 / tIntBlk k l r ≤ (1 / etaScaleBlk k) * (4 : ℝ) ^ (l + r) := by
        unfold tIntBlk
        have h4 : (1 / 4 : ℝ) ^ (l + r) * (4 : ℝ) ^ (l + r) = 1 := by rw [← mul_pow]; norm_num
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) he0]
        exact le_of_eq (calc 1 * etaScaleBlk k = etaScaleBlk k := one_mul _
          _ = etaScaleBlk k * ((1 / 4 : ℝ) ^ (l + r) * (4 : ℝ) ^ (l + r)) := by rw [h4, mul_one]
          _ = (4 : ℝ) ^ (l + r) * (etaScaleBlk k * (1 / 4 : ℝ) ^ (l + r)) := by ring)
      by_cases hAB : C2Blk * (k + 1) ≤ l ∨ 1 ≤ r
      · refine blk_balanced_tail hRH hK hlog hl1 hlD hrD (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ L by linarith) (by have := Nat.cast_nonneg (α := ℝ) r; linarith : -(r : ℝ) / 2 ≤ 0))
          (by unfold tIntBlk; positivity) ht_inv (blk_ratio_AB hK hlog hl1 hAB) (cInt l r n) fun J hJ => ?_
        have hJc : J.card = l := (Finset.mem_powersetCard.mp hJ).2
        have hprod_m : N ^ l ≤ ((J.prod (mBlk K) : ℕ) : ℝ) := by
          rw [Nat.cast_prod]; calc N ^ l = ∏ _e ∈ J, N := by rw [Finset.prod_const, hJc]
            _ ≤ ∏ e ∈ J, (mBlk K e : ℝ) := by gcongr with e _; exact (hbb.1 e).1
        have hR_bd : |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J r ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))| ≤
            ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)) ^ ((1:ℝ)/100) * L ^ (-(r : ℝ) / 2) := by
          by_cases hr0 : r = 0
          · subst hr0; simp only [R_EJ, elemSymR, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
              Nat.cast_one, div_one, one_mul, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
            exact abs_floor_sub_le_rpow (div_nonneg hn_pos.le (Nat.cast_nonneg _))
          · exact (R_EJ_blk_bound hRH hK hhk (hJc.le.trans hlD) (by omega : 1 ≤ r) (div_nonneg hn_pos.le (Nat.cast_nonneg _))).trans_eq
              (by congr 2; ring)
        dsimp only [cInt]
        rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
          Finset.abs_prod, Finset.prod_eq_one fun e _ => hbb.2.1 e, mul_one]
        calc _ ≤ (n : ℝ) ^ (-(1:ℝ)/100) * (((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)) ^ ((1:ℝ)/100) * L ^ (-(r : ℝ) / 2)) := by gcongr
          _ = L ^ (-(r : ℝ) / 2) * ((J.prod (mBlk K) : ℕ) : ℝ) ^ (-(1:ℝ)/100) := by
              have hne_n : (n : ℝ) ^ ((1:ℝ)/100) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
              have hn_neg : (n : ℝ) ^ (-(1:ℝ)/100) = ((n : ℝ) ^ ((1:ℝ)/100))⁻¹ := by
                rw [show -(1:ℝ)/100 = -((1:ℝ)/100) by ring, Real.rpow_neg hn_pos.le]
              have hJ_neg : ((J.prod (mBlk K) : ℕ) : ℝ) ^ (-(1:ℝ)/100) = (((J.prod (mBlk K) : ℕ) : ℝ) ^ ((1:ℝ)/100))⁻¹ := by
                rw [show -(1:ℝ)/100 = -((1:ℝ)/100) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
              rw [Real.div_rpow hn_pos.le (Nat.cast_nonneg _), hn_neg, hJ_neg, div_eq_mul_inv]
              calc ((n : ℝ) ^ ((1:ℝ)/100))⁻¹ * ((n : ℝ) ^ ((1:ℝ)/100) * (((J.prod (mBlk K) : ℕ) : ℝ) ^ ((1:ℝ)/100))⁻¹ * L ^ (-(r : ℝ) / 2))
                  = (((n : ℝ) ^ ((1:ℝ)/100))⁻¹ * (n : ℝ) ^ ((1:ℝ)/100)) * (L ^ (-(r : ℝ) / 2) * (((J.prod (mBlk K) : ℕ) : ℝ) ^ ((1:ℝ)/100))⁻¹) := by ring
                _ = L ^ (-(r : ℝ) / 2) * (((J.prod (mBlk K) : ℕ) : ℝ) ^ ((1:ℝ)/100))⁻¹ := by rw [inv_mul_cancel₀ hne_n, one_mul]
          _ ≤ L ^ (-(r : ℝ) / 2) * (N ^ l) ^ (-(1:ℝ)/100) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (pow_pos hb.hN_pos l) hprod_m (by norm_num))
                (Real.rpow_nonneg hL_pos.le _)
          _ = L ^ (-(r : ℝ) / 2) * N ^ (-(l : ℝ) / 100) := by
              rw [← Real.rpow_natCast N l, ← Real.rpow_mul hb.hN_pos.le]; congr 2; ring
      · -- Case C1: `l < C2Blk * (k + 1)`, `r = 0`, `n ≥ uCutBlk k * N^l`
        have hl_lt : l < C2Blk * (k + 1) := by omega
        have hr0 : r = 0 := by omega
        have hn_big : uCutBlk k * N ^ l ≤ (n : ℝ) := by
          rcases hcond with h | h | h
          · exact absurd (Or.inl h) hAB
          · exact absurd (Or.inr h) hAB
          · exact h
        subst hr0
        refine blk_balanced_tail hRH hK hlog hl1 hlD (Nat.zero_le _)
          (B_eff := (uCutBlk k) ^ (-(1:ℝ)/100)) (t_thr := tIntBlk k l 0)
          (Real.rpow_nonneg (by linarith [uCutBlk_ge1 k]) _)
          (Real.rpow_le_one_of_one_le_of_nonpos (uCutBlk_ge1 k) (by norm_num))
          (by unfold tIntBlk; positivity) ht_inv ?_ (cInt l 0 n) fun J _ => ?_
        · -- Check main ratio for C1
          have hsq_le : Real.sqrt (kp / (l : ℝ)) ≤ kp :=
            (Real.sqrt_le_sqrt ((div_le_self (by positivity) (by exact_mod_cast hl1)).trans (le_self_pow₀ hkp1 (by norm_num)))).trans_eq (Real.sqrt_sq (by positivity))
          have hu1_bd : (4 * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ))) ^ l ≤ u1Blk k := by
            rw [u1Blk_eq]
            calc _ ≤ (4 * (217 * kp + 1)) ^ l := pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) l
              _ ≤ (10 ^ 3 * kp) ^ l := pow_le_pow_left₀ (by positivity) (by linarith) l
              _ ≤ (10 ^ 3 * kp) ^ (C2Blk * (k + 1)) := pow_le_pow_right₀ (by linarith) hl_lt.le
          have huc_root : (uCutBlk k) ^ (-(1:ℝ)/100) = ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k)⁻¹ := by
            rw [uCutBlk_eq]
            rw [← Real.rpow_natCast _ 100, ← Real.rpow_mul (by have := u1Blk_ge1 k; positivity),
              show ((100 : ℕ) : ℝ) * (-(1 : ℝ) / 100) = -1 by norm_num, Real.rpow_neg_one]
          unfold tIntBlk
          have h4 : (1 / 4 : ℝ) ^ l * (4 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
          rw [add_zero, huc_root]
          have hrew : ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k / etaScaleBlk k)⁻¹ *
              (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l / (etaScaleBlk k * (1 / 4 : ℝ) ^ l) =
              (4 * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ))) ^ l /
              ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k) := by
            have h4inv : ((1 / 4 : ℝ) ^ l)⁻¹ = (4 : ℝ) ^ l := inv_eq_of_mul_eq_one_right h4
            rw [inv_div, mul_pow, div_eq_mul_inv, mul_inv, h4inv]
            have he_cancel : etaScaleBlk k * (etaScaleBlk k)⁻¹ = 1 := mul_inv_cancel₀ he0.ne'
            calc (etaScaleBlk k / ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k)) *
                  (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l * ((etaScaleBlk k)⁻¹ * (4 : ℝ) ^ l)
                = (etaScaleBlk k * (etaScaleBlk k)⁻¹) *
                  ((4 : ℝ) ^ l * (217 * Real.sqrt (kp / (l : ℝ)) + (1 / 10 ^ 20 : ℝ)) ^ l /
                    ((16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k)) := by ring
              _ = _ := by rw [he_cancel, one_mul]
          rw [hrew, div_le_iff₀ (by have := u1Blk_ge1 k; positivity)]
          calc _ ≤ u1Blk k := hu1_bd
            _ ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ l * (16 : ℝ) ^ (C2Blk * (k + 1) + 1) * u1Blk k := by
                have h1 : (2 : ℝ) * (8 : ℝ) ^ l ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) := by
                  calc _ ≤ (16 : ℝ) * (16 : ℝ) ^ l := mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) l) (by positivity) (by norm_num)
                    _ = (16 : ℝ) ^ (l + 1) := by rw [pow_succ]; ring
                    _ ≤ (16 : ℝ) ^ (C2Blk * (k + 1) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
                have h8 : (1 / 8 : ℝ) ^ l * (8 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
                have h2 : (1 : ℝ) ≤ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ l * (16 : ℝ) ^ (C2Blk * (k + 1) + 1) := by
                  calc (1 : ℝ) = (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ l * (2 * (8 : ℝ) ^ l) := by
                        linear_combination (-h8)
                    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
                exact le_mul_of_one_le_left (by linarith [u1Blk_ge1 k]) h2
            _ = _ := by ring
        · -- Coefficient bound for C1: `|R_EJ(z)| ≤ 1` when `r = 0`
          dsimp only [cInt]
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (n:ℝ)^(-(1:ℝ)/100)),
            Finset.abs_prod, Finset.prod_eq_one fun e _ => hbb.2.1 e, mul_one]
          have hR0 : |R_EJ (mBlk K) (sgnBlk K) (qBlk K k) J 0 ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))| ≤ 1 := by
            simp only [R_EJ, elemSymR, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
              Nat.cast_one, div_one, one_mul, mul_one]
            have hx0 : 0 ≤ (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ) := by positivity
            exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one ((n:ℝ)/((J.prod (mBlk K):ℕ):ℝ))], by linarith [Nat.floor_le hx0]⟩
          calc _ ≤ (n : ℝ) ^ (-(1:ℝ)/100) * 1 := by gcongr
            _ = (n : ℝ) ^ (-(1:ℝ)/100) := mul_one _
            _ ≤ (uCutBlk k * N ^ l) ^ (-(1:ℝ)/100) :=
                Real.rpow_le_rpow_of_nonpos (mul_pos (lt_of_lt_of_le zero_lt_one (uCutBlk_ge1 k)) (pow_pos hb.hN_pos l)) hn_big (by norm_num)
            _ = (uCutBlk k) ^ (-(1:ℝ)/100) * N ^ (-(l : ℝ) / 100) := by
                rw [Real.mul_rpow (by linarith [uCutBlk_ge1 k]) (by positivity), ← Real.rpow_natCast N l, ← Real.rpow_mul hb.hN_pos.le]; congr 2; ring
    · simp only [hcond, false_and, ite_false]
      have hz : probE (qBlk K k) (fun _ => (0 : ℝ)) = 0 := by
        simpa using probE_const_mul (qBlk K k) (0 : ℝ) (fun _ => (1 : ℝ))
      rw [hz]; positivity
  dsimp only
  rw [probE_sum]
  have hsum1 : ∑ l ∈ Finset.Ico 1 D0, probE (qBlk K k) (fun ω =>
      ∑ r ∈ Finset.range (D0 - l), ∑ n ∈ Finset.Icc 1 ⌊N ^ (2 * (l + r) + 1)⌋₊,
        if (C2Blk * (k + 1) ≤ l ∨ 1 ≤ r ∨ uCutBlk k * N ^ l ≤ (n : ℝ)) ∧
          tIntBlk k l r ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            cInt l r n J * ∏ e ∈ J, etaE (qBlk K k) e ω|
        then 1 else 0) ≤
      ∑ l ∈ Finset.Ico 1 D0, ∑ r ∈ Finset.range (D0 - l), (N ^ (-(5 : ℝ))) ^ (l + r) := by
    refine Finset.sum_le_sum fun l hl => ?_
    rw [probE_sum]; refine Finset.sum_le_sum fun r hr => ?_
    rw [probE_sum]
    refine (Finset.sum_le_sum (hpt l hl r hr)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hl1 : 1 ≤ l := (Finset.mem_Ico.mp hl).1
    calc (⌊N ^ (2 * (l + r) + 1)⌋₊ : ℝ) * N ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ))
        ≤ N ^ (2 * (l + r) + 1) * N ^ (-(8 : ℝ) * ((l + r : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
      _ = N ^ (1 - 6 * ((l + r : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast N (2 * (l + r) + 1), ← Real.rpow_add hb.hN_pos]; congr 1; push_cast; ring
      _ ≤ N ^ (-(5 : ℝ) * ((l + r : ℕ) : ℝ)) := by
          have hlr1 : (1 : ℝ) ≤ ((l + r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l + r)
          exact Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith)
      _ = (N ^ (-(5 : ℝ))) ^ (l + r) := by rw [← Real.rpow_natCast _ (l + r), ← Real.rpow_mul hb.hN_pos.le]
  have hN5 : N ^ (-(5 : ℝ)) ≤ 1 / 80 := by
    rw [Real.rpow_neg hb.hN_pos.le, one_div (80 : ℝ)]
    exact inv_anti₀ (by norm_num) ((by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (80:ℝ) ≤ N).trans
      ((Real.rpow_one N).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num : (1:ℝ) ≤ 5))))
  exact hsum1.trans ((double_sum_geom_le (by positivity) (by linarith) D0).trans (by linarith))

/-- Probability bound for the `E6` small part (`1 ≤ l < C2Blk*(k+1), r = 0, n < uCutBlk*N^l`) assuming `¬E5` (`≤ 1/20`). -/
lemma blk_E6_small_prob_le (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hlog : logThresholdBlk k ≤ Real.log ((K ^ 2 : ℕ) : ℝ)) :
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    probE (qBlk K k) (fun ω =>
      if (∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)),
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (N ^ (-(l : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) *
              (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tLinBlk k l 0) ∧
         (∃ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
          tIntBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
              ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω|)
      then 1 else 0) ≤ 1 / 20 := by
  have hb := aBox_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hqb := q_bounds hRH hK (by
    have h1 := hk_big_of_log_ge hlog; have hL_pos : 0 < Real.log N := by linarith [hb.hlogN]
    have hkp1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    by_contra hgt; push Not at hgt
    have : (Real.log N) ^ 3 < ((k + 1 : ℕ) : ℝ) ^ 3 := pow_lt_pow_left₀ hgt hL_pos.le (by norm_num)
    have : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((k + 1 : ℕ) : ℝ) ^ 52 := pow_le_pow_right₀ hkp1 (by norm_num)
    linarith [show ((k + 1 : ℕ) : ℝ) ^ 52 ≤ 10 ^ 100 * ((k + 1 : ℕ) : ℝ) ^ 52 by linarith [show 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 52 by positivity]])
  dsimp only
  have hstep : ∀ ω, ((∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)),
        |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          (N ^ (-(l : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) * (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tLinBlk k l 0) ∧
      (∃ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
        tIntBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
            ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω|)) →
      ∃ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
        tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω| := by
    rintro ω ⟨hlin, l, hl, n, hn, hbig⟩
    refine ⟨l, hl, n, hn, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn_hi : (n : ℝ) ≤ uCutBlk k * N ^ l :=
      (by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ ⌊uCutBlk k * N ^ l⌋₊).trans
        (Nat.floor_le (by have := uCutBlk_ge1 k; positivity))
    have hlin_eq : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) * ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω =
        ((n : ℝ) / N ^ l) ^ ((99 : ℝ) / 100) *
          ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (N ^ (-(l : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) * (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => ?_
      rw [Real.div_rpow hn_pos.le (by positivity)]
      have h1 : (n : ℝ) ^ (-(1:ℝ)/100) * (n : ℝ) = (n : ℝ) ^ ((99:ℝ)/100) := by
        conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have h2 : (N ^ l) ^ ((99:ℝ)/100) = N ^ (-(l:ℝ)/100) * N ^ l := by
        rw [← Real.rpow_natCast N l, ← Real.rpow_mul hb.hN_pos.le, ← Real.rpow_add hb.hN_pos]
        congr 1; ring
      have hNne : (N ^ l) ^ ((99:ℝ)/100) ≠ 0 := (Real.rpow_pos_of_pos (pow_pos hb.hN_pos l) _).ne'
      calc ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) * ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) * ∏ e ∈ J, etaE (qBlk K k) e ω
          = ((n : ℝ) ^ (-(1:ℝ)/100) * (n : ℝ)) * ((∏ e ∈ J, sgnBlk K e) / ((J.prod (mBlk K) : ℕ) : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω) := by ring
        _ = (n : ℝ) ^ ((99:ℝ)/100) * ((∏ e ∈ J, sgnBlk K e) / ((J.prod (mBlk K) : ℕ) : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω) := by rw [h1]
        _ = ((n : ℝ) ^ ((99:ℝ)/100) / (N ^ l) ^ ((99:ℝ)/100)) * (N ^ l) ^ ((99:ℝ)/100) *
              ((∏ e ∈ J, sgnBlk K e) / ((J.prod (mBlk K) : ℕ) : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω) := by
            rw [div_mul_cancel₀ _ hNne]
        _ = ((n : ℝ) ^ ((99:ℝ)/100) / (N ^ l) ^ ((99:ℝ)/100)) *
              ((N ^ (-(l:ℝ)/100) * ((∏ e ∈ J, sgnBlk K e) * (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) * ∏ e ∈ J, etaE (qBlk K k) e ω) := by
            rw [h2]; ring
    have hlin_bd : |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) * ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tIntBlk k l 0 / 2 := by
      rw [hlin_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (div_pos hn_pos (pow_pos hb.hN_pos l)) _)]
      have hrat : ((n : ℝ) / N ^ l) ^ ((99:ℝ)/100) ≤ uCutBlk k :=
        (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (pow_pos hb.hN_pos l)).mpr hn_hi) (by norm_num)).trans
          ((Real.rpow_le_rpow_of_exponent_le (uCutBlk_ge1 k) (by norm_num : (99:ℝ)/100 ≤ 1)).trans_eq (Real.rpow_one _))
      have htl : tLinBlk k l 0 = tIntBlk k l 0 / (2 * uCutBlk k) := by
        unfold tLinBlk tIntBlk; rw [ite_eq_left ⟨(Finset.mem_Ico.mp hl).2, rfl⟩, add_zero]; ring
      calc _ ≤ uCutBlk k * tLinBlk k l 0 := mul_le_mul hrat (hlin l hl) (abs_nonneg _) (by linarith [uCutBlk_ge1 k])
        _ = tIntBlk k l 0 / 2 := by rw [htl]; field_simp [(show uCutBlk k ≠ 0 by linarith [uCutBlk_ge1 k])]
    have hsp : ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
            ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω =
        (n : ℝ) ^ (-(1:ℝ)/100) * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω -
        ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
          ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) * ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
          ∏ e ∈ J, etaE (qBlk K k) e ω := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun J _ => by ring
    rw [hsp] at hbig
    set S1 : ℝ := (n : ℝ) ^ (-(1:ℝ)/100) * ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω
    set S2 : ℝ := ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
      ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) * ((n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
      ∏ e ∈ J, etaE (qBlk K k) e ω
    have htri : |S1 - S2| ≤ |S1| + |S2| := abs_sub S1 S2
    have hrew : |S1| = (n : ℝ) ^ (-(1:ℝ)/100) * |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
        (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω| := by
      dsimp only [S1]; rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
    linarith
  have hsum_le : probE (qBlk K k) (fun ω =>
      if (∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)),
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (N ^ (-(l : ℝ) / 100) * ((∏ e ∈ J, sgnBlk K e) *
              (N ^ l / ((J.prod (mBlk K) : ℕ) : ℝ)))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω| ≤ tLinBlk k l 0) ∧
         (∃ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
          tIntBlk k l 0 ≤ |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            ((n : ℝ) ^ (-(1:ℝ)/100) * (∏ e ∈ J, sgnBlk K e) *
              ((⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) - (n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ))) *
            ∏ e ∈ J, etaE (qBlk K k) e ω|)
      then 1 else 0) ≤
      ∑ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), probE (qBlk K k) (fun ω =>
        if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
          tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
              (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
                ∏ e ∈ J, etaE (qBlk K k) e ω|
        then 1 else 0) := by
    rw [← probE_sum]; refine probE_mono hqb.hq01 fun ω => ?_
    let gTerm : ℕ → ℝ := fun l =>
      if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
        tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω|
      then 1 else 0
    have hgnn : ∀ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), 0 ≤ gTerm l := fun l _ => by
      dsimp only [gTerm]; split_ifs <;> norm_num
    change _ ≤ ∑ l ∈ Finset.Ico 1 (C2Blk * (k + 1)), gTerm l
    split_ifs with h
    · obtain ⟨l, hl, hn⟩ := hstep ω h
      have hgl : gTerm l = 1 := ite_eq_left hn
      exact hgl.symm.le.trans (Finset.single_le_sum hgnn hl)
    · exact Finset.sum_nonneg hgnn
  refine hsum_le.trans ?_
  have hC2_ge3 : 3 ≤ C2Blk * (k + 1) := by unfold C2Blk; omega
  have h1m : 1 ∈ Finset.Ico 1 (C2Blk * (k + 1)) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have h2m : 2 ∈ (Finset.Ico 1 (C2Blk * (k + 1))).erase 1 := Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_Ico.mpr ⟨by norm_num, by omega⟩⟩
  rw [← Finset.add_sum_erase _ _ h1m, ← Finset.add_sum_erase _ _ h2m]
  have hl1_bd : probE (qBlk K k) (fun ω =>
      if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ 1⌋₊,
        tIntBlk k 1 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
          |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 1,
            (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
              ∏ e ∈ J, etaE (qBlk K k) e ω|
      then 1 else 0) ≤ 1 / 1000 := by
    have hrew : (fun ω : BlkIdx K → Bool =>
        if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ 1⌋₊,
          tIntBlk k 1 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 1,
              (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
                ∏ e ∈ J, etaE (qBlk K k) e ω|
        then (1 : ℝ) else 0) =
        fun ω => if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N⌋₊,
          tIntBlk k 1 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
            |∑ e : BlkIdx K, sgnBlk K e * (⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ : ℝ) * etaE (qBlk K k) e ω|
        then 1 else 0 := by
      funext ω; congr 1; simp only [pow_one]
      refine propext (exists_congr fun n => and_congr_right fun _ => ?_)
      rw [show ∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard 1,
          (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) * ∏ e ∈ J, etaE (qBlk K k) e ω =
        ∑ e : BlkIdx K, sgnBlk K e * (⌊(n : ℝ) / (mBlk K e : ℝ)⌋₊ : ℝ) * etaE (qBlk K k) e ω by
          symm; refine Finset.sum_bij (fun e _ => ({e} : Finset (BlkIdx K)))
            (fun e _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton e⟩)
            (fun _ _ _ _ h => Finset.singleton_injective h)
            (fun J hJ => by obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hJ).2; exact ⟨e, Finset.mem_univ _, rfl⟩)
            (fun e _ => by simp)]
    rw [hrew]; exact chaos_l1_max_prob_le hRH hK hlog
  have hl2_bd := chaos_l2_max_prob_le hRH hK hlog
  have hrest_bd : ∑ l ∈ ((Finset.Ico 1 (C2Blk * (k + 1))).erase 1).erase 2,
      probE (qBlk K k) (fun ω =>
        if ∃ n ∈ Finset.Icc 1 ⌊uCutBlk k * N ^ l⌋₊,
          tIntBlk k l 0 / 2 ≤ (n : ℝ) ^ (-(1:ℝ)/100) *
            |∑ J ∈ (Finset.univ : Finset (BlkIdx K)).powersetCard l,
              (∏ e ∈ J, sgnBlk K e) * (⌊(n : ℝ) / ((J.prod (mBlk K) : ℕ) : ℝ)⌋₊ : ℝ) *
                ∏ e ∈ J, etaE (qBlk K k) e ω|
        then 1 else 0) ≤ 1 / 1000 := by
    calc _ ≤ ∑ _l ∈ ((Finset.Ico 1 (C2Blk * (k + 1))).erase 1).erase 2, (1 / (1000 * ((C2Blk * (k + 1) : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun l hl => by
            have hne2 : l ≠ 2 := (Finset.mem_erase.mp hl).1
            have h1 := Finset.mem_erase.mp (Finset.mem_erase.mp hl).2
            have hI := Finset.mem_Ico.mp h1.2
            exact chaos_l3_max_prob_le hRH hK hlog (by omega) hI.2
      _ = ((((Finset.Ico 1 (C2Blk * (k + 1))).erase 1).erase 2).card : ℝ) * (1 / (1000 * ((C2Blk * (k + 1) : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((C2Blk * (k + 1) : ℕ) : ℝ) * (1 / (1000 * ((C2Blk * (k + 1) : ℕ) : ℝ))) := by
          gcongr; exact_mod_cast (Finset.card_erase_le.trans (Finset.card_erase_le.trans (by rw [Nat.card_Ico]; omega)))
      _ = 1 / 1000 := by field_simp [(show ((C2Blk * (k + 1) : ℕ) : ℝ) ≠ 0 by unfold C2Blk; positivity)]
  have h12 : (1 / (1000 * ((C2Blk * (k + 1) : ℕ) : ℝ))) ≤ 1 / 1000 := by
    have hc1 : (1 : ℝ) ≤ ((C2Blk * (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ C2Blk * (k + 1))
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only at hl2_bd
  linarith

end BH04
end
