import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock2
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlockCrit2

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

structure ElemSymBlkProps (K k : ℕ) (J : Finset (BlkIdx K)) (r : ℕ) : Prop where
  hs1 : ‖elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r 1‖ ≤
      (Real.exp 2 / ((K ^ 2 : ℕ) : ℝ) ^ ((5:ℝ)/4)) ^ r
  hcrit_sgn : ∀ t : ℝ, Real.log (2 + |t|) ≤ 24 * (r : ℝ) * Real.log ((K ^ 2 : ℕ) : ℝ) →
      ‖elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r
        (((1 / 2 + 1 / Real.log ((K ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (10 ^ 31 * ((k + 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 19 /
        ((K ^ 2 : ℕ) : ℝ) ^ ((49:ℝ)/50)) ^ r
  hcrit_one : ∀ t : ℝ, ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/4) ≤ |t| →
      Real.log (2 + |t|) ≤ 24 * (r : ℝ) * Real.log ((K ^ 2 : ℕ) : ℝ) →
      ‖elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r
        (((1 / 2 + 1 / Real.log ((K ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (10 ^ 31 * ((k + 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 19 /
        ((K ^ 2 : ℕ) : ℝ) ^ ((49:ℝ)/50)) ^ r
  htriv_half : ∀ (sgn : BlkIdx K → ℝ) (s : ℂ), (∀ e, |sgn e| = 1) → 1 / 2 ≤ s.re →
      ‖elemSym (mBlk K) sgn (qBlk K k) (Finset.univ \ J) r s‖ ≤
        (3 * ((k + 1 : ℕ) : ℝ) / Real.log ((K ^ 2 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ (-(12:ℝ)/25)) ^ r
  htriv_one : ‖elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r 1‖ ≤
      (3 * ((k + 1 : ℕ) : ℝ) / Real.log ((K ^ 2 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ (-(49:ℝ)/50)) ^ r

set_option maxHeartbeats 1200000 in
lemma elemSym_blk_bounds (hRH : RiemannHypothesis) {K k : ℕ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hkK : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    {J : Finset (BlkIdx K)} (hJ : J.card ≤ D0Blk K k) {r : ℕ} (hr : 1 ≤ r) :
    ElemSymBlkProps K k J r := by
  have hb := aBox_bounds hK
  have hqb := q_bounds hRH hK hkK
  have hbb := blk_basic_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hN_cast : (K : ℝ) ^ 2 = N := by dsimp only [N]; push_cast; rfl
  set L : ℝ := Real.log N
  set δ0 : ℝ := 1 / L
  set kp : ℝ := ((k + 1 : ℕ) : ℝ)
  have hL_ge : 40000 ≤ L := hb.hlogN
  have hL_pos : 0 < L := by linarith
  have hL_ge1 : 1 ≤ L := by linarith
  have hkp1 : 1 ≤ kp := by dsimp only [kp]; exact_mod_cast (by omega : 1 ≤ k + 1)
  have hδ0 : 0 < δ0 := by dsimp only [δ0]; positivity
  have hδ1 : δ0 ≤ 1 / 4 := by
    dsimp only [δ0]; rw [div_le_iff₀ hL_pos]; linarith
  have hN_δ0 : N ^ δ0 = Real.exp 1 := by
    dsimp only [δ0, L]; rw [Real.rpow_def_of_pos hb.hN_pos, mul_one_div_cancel hL_pos.ne']
  have hlog9 : Real.log (9 * N) ≤ 2 * L := by
    have : 9 * N ≤ N ^ 2 := by nlinarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
    have := Real.log_le_log (by linarith [hb.hN_pos]) this; rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlog_pow_20 : L ^ 20 ≤ N ^ ((1:ℝ)/5) := by
    have h1 := log_pow_le_rpow (x := N) hb.hN_ge1 (k := 20) (by norm_num) (α := 1 / 10) (by norm_num)
    simp only [Nat.cast_ofNat] at h1
    have hN10 : (200 : ℝ) ^ 20 ≤ N ^ ((1:ℝ)/10) := by
      have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/10)
      rw [← Real.exp_mul] at h
      have hc : (200 : ℝ) ^ 20 ≤ Real.exp 4000 := by
        calc (200 : ℝ) ^ 20 ≤ (Real.exp 6) ^ 20 :=
              pow_le_pow_left₀ (by norm_num) (by
                have h2 : (200 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
                exact h2.trans (by
                  calc (2.7 : ℝ) ^ 6 ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
                    _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num)) 20
          _ = Real.exp 120 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp 4000 := Real.exp_le_exp.mpr (by norm_num)
      exact hc.trans (by
        have h' : Real.exp (40000 * (1 / 10)) ≤ N ^ ((1:ℝ)/10) := by
          simpa [show ((K : ℝ) ^ 2) = N from hN_cast] using h
        rwa [show (40000 : ℝ) * (1 / 10) = 4000 by norm_num] at h')
    calc L ^ 20 ≤ ((20 : ℝ) / (1 / 10)) ^ 20 * N ^ ((1:ℝ)/10) := h1
      _ = (200 : ℝ) ^ 20 * N ^ ((1:ℝ)/10) := by norm_num
      _ ≤ N ^ ((1:ℝ)/10) * N ^ ((1:ℝ)/10) := mul_le_mul_of_nonneg_right hN10 (by positivity)
      _ = N ^ ((1:ℝ)/5) := by rw [← Real.rpow_add hb.hN_pos]; norm_num; exact congrArg (· ^ ((1:ℝ)/5)) hN_cast
  have h10_28_N : (10 : ℝ) ^ 28 ≤ N ^ ((1:ℝ)/100) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/100)
    rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 100) = 400 by norm_num] at h
    have hc : (10 : ℝ) ^ 28 ≤ Real.exp 400 := by
      calc (10 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 100 := by norm_num
        _ ≤ (Real.exp 1) ^ 100 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 100
        _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp 400 := Real.exp_le_exp.mpr (by norm_num)
    exact hc.trans h
  have hD0_le : (D0Blk K k : ℝ) ≤ 2001 * kp * N ^ ((1:ℝ)/100) / L := by
    unfold D0Blk
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) by positivity)
    have hM1 : (1 : ℝ) ≤ (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) := by
      rw [one_le_div (Real.rpow_pos_of_pos hb.hN_pos _)]
      refine le_trans ?_ hqb.hM_lo
      have hL_le : 2 * L ≤ N ^ ((1:ℝ)/100) := by
        have h2 : (2 : ℝ) ≤ L ^ 19 := by
          have : (2 : ℝ) ≤ L := by linarith
          calc (2 : ℝ) ≤ L := this
            _ ≤ L ^ 19 := le_self_pow₀ hL_ge1 (by norm_num)
        have : L ^ 20 ≤ N ^ ((1:ℝ)/5) := hlog_pow_20
        have hN20 : 2 * L ≤ N ^ ((1:ℝ)/100) := by
          have hlog := log_pow_le_rpow (x := N) hb.hN_ge1 (k := 1) (by norm_num) (α := 1 / 200) (by norm_num)
          simp only [pow_one, Nat.cast_one] at hlog
          have hN200 : (400 : ℝ) ≤ N ^ ((1:ℝ)/200) := by
            have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/200)
            rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 200) = 200 by norm_num] at h
            have h400 : (400 : ℝ) ≤ Real.exp 200 := by
              have hs := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 200 by norm_num) 3
              norm_num [Finset.sum_range_succ, Nat.factorial] at hs; linarith
            exact h400.trans h
          calc 2 * L ≤ 2 * (200 * N ^ ((1:ℝ)/200)) := by linarith
            _ = 400 * N ^ ((1:ℝ)/200) := by ring
            _ ≤ N ^ ((1:ℝ)/200) * N ^ ((1:ℝ)/200) := mul_le_mul_of_nonneg_right hN200 (by positivity)
            _ = N ^ ((1:ℝ)/100) := by
                rw [← Real.rpow_add hb.hN_pos]; norm_num; exact congrArg (· ^ ((1:ℝ)/100)) hN_cast
        exact hN20
      calc N ^ ((1:ℝ)/100) = N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/100) / N ^ ((1:ℝ)/100) := by field_simp
        _ = N ^ ((1:ℝ)/50) / N ^ ((1:ℝ)/100) := by
            congr 1; rw [← Real.rpow_add hb.hN_pos]; norm_num; exact congrArg (· ^ ((1:ℝ)/50)) hN_cast
        _ ≤ N ^ ((1:ℝ)/50) / (2 * L) := div_le_div_of_nonneg_left (by positivity) (by positivity) hL_le
        _ ≤ kp * N ^ ((1:ℝ)/50) / (2 * L) := div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) hkp1) (by positivity)
    have hM_div : (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) ≤ kp * N ^ ((1:ℝ)/100) / L := by
      calc (MBlk K k : ℝ) / N ^ ((1:ℝ)/100)
          ≤ (kp * N ^ ((1:ℝ)/50) / L) / N ^ ((1:ℝ)/100) := div_le_div_of_nonneg_right hqb.hM_le (by positivity)
        _ = kp * (N ^ ((1:ℝ)/50) / N ^ ((1:ℝ)/100)) / L := by ring
        _ = kp * N ^ ((1:ℝ)/100) / L := by
            congr 2; rw [← Real.rpow_sub hb.hN_pos]; norm_num; exact congrArg (· ^ ((1:ℝ)/100)) hN_cast
    change (⌈2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100)⌉₊ : ℝ) < 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) + 1 at h1
    change (⌈2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100)⌉₊ : ℝ) ≤ 2001 * kp * N ^ ((1:ℝ)/100) / L
    have h2000 : 2000 * (MBlk K k : ℝ) / N ^ ((1:ℝ)/100) = 2000 * ((MBlk K k : ℝ) / N ^ ((1:ℝ)/100)) := mul_div_assoc _ _ _
    have h2001 : 2001 * kp * N ^ ((1:ℝ)/100) / L = 2001 * (kp * N ^ ((1:ℝ)/100) / L) := by ring
    linarith [h1, hM1, hM_div, h2000, h2001]
  have hqmax : ∀ e : BlkIdx K, qBlk K k e ≤ 60 * kp * L * N ^ (-(49:ℝ)/50) := fun e => by
    have hlog9_ge1 : 1 ≤ Real.log (9 * N) := by linarith [hb.hlogN, Real.log_le_log hb.hN_pos (by linarith [hb.hN_pos] : N ≤ 9 * N)]
    have hq00 : q00Blk K k ≤ kp * N ^ (-(49:ℝ)/50) / L := hqb.hq00_le
    have hL9_sq : (Real.log (9 * N)) ^ 2 ≤ 4 * L ^ 2 := by nlinarith [hlog9, Real.log_nonneg (show (1:ℝ) ≤ 9 * N by linarith [hb.hN_ge1])]
    have hprod : (kp * N ^ (-(49:ℝ)/50) / L) * (4 * L ^ 2) = 4 * kp * L * N ^ (-(49:ℝ)/50) := by field_simp
    cases e with
    | inl ab =>
      refine (hqb.hq0_pt ab).trans ?_
      have h1 : q00Blk K k * (Real.log (9 * N)) ^ 2 ≤ (kp * N ^ (-(49:ℝ)/50) / L) * (4 * L ^ 2) :=
        mul_le_mul hq00 hL9_sq (by positivity) (by positivity)
      rw [hprod] at h1; linarith [show 0 ≤ kp * L * N ^ (-(49:ℝ)/50) by positivity]
    | inr p =>
      have hsq : Real.log (9 * N) ≤ (Real.log (9 * N)) ^ 2 := by nlinarith
      have h1 : qBlk K k (Sum.inr p) ≤ 15 * (kp * N ^ (-(49:ℝ)/50) / L) * (4 * L ^ 2) :=
        (hqb.hq1_pt p).trans (by
          calc 15 * q00Blk K k * Real.log (9 * N)
              ≤ 15 * (kp * N ^ (-(49:ℝ)/50) / L) * (4 * L ^ 2) := by
                have := mul_le_mul hq00 (hsq.trans hL9_sq) (by linarith) (by positivity)
                linarith)
      rw [show 15 * (kp * N ^ (-(49:ℝ)/50) / L) * (4 * L ^ 2) = 15 * ((kp * N ^ (-(49:ℝ)/50) / L) * (4 * L ^ 2)) by ring, hprod] at h1
      linarith
  have hJ_sum : ∀ (sgn : BlkIdx K → ℝ) (s : ℂ), (∀ e, |sgn e| = 1) → 0 ≤ s.re →
      ‖∑ e ∈ J, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤
        120060 * kp ^ 2 * N ^ (-(97:ℝ)/100 - s.re) := fun sgn s hsgn hsr => by
    calc _ ≤ ∑ e ∈ J, qBlk K k e * (mBlk K e : ℝ) ^ (-s.re) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
          have hm_pos : 0 < mBlk K e := by
            have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqb.hq01 e).1, hsgn e, mul_one,
            Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re]
      _ ≤ ∑ _e ∈ J, (60 * kp * L * N ^ (-(49:ℝ)/50)) * N ^ (-s.re) :=
          Finset.sum_le_sum fun e _ => mul_le_mul (hqmax e)
            (Real.rpow_le_rpow_of_nonpos hb.hN_pos (hbb.1 e).1 (by linarith)) (by positivity) (by positivity)
      _ = (J.card : ℝ) * (60 * kp * L * N ^ (-(49:ℝ)/50 - s.re)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; congr 1
          have hpw : N ^ (-(49:ℝ)/50) * N ^ (-s.re) = N ^ (-(49:ℝ)/50 - s.re) := by
            rw [← Real.rpow_add hb.hN_pos]; congr 1
          linear_combination 60 * kp * L * hpw
      _ ≤ (2001 * kp * N ^ ((1:ℝ)/100) / L) * (60 * kp * L * N ^ (-(49:ℝ)/50 - s.re)) :=
          mul_le_mul_of_nonneg_right ((show (J.card : ℝ) ≤ D0Blk K k by exact_mod_cast hJ).trans hD0_le) (by positivity)
      _ = 120060 * kp ^ 2 * N ^ (-(97:ℝ)/100 - s.re) := by
          have : N ^ ((1:ℝ)/100) * N ^ (-(49:ℝ)/50 - s.re) = N ^ (-(97:ℝ)/100 - s.re) := by
            rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
          have hL0 : L ≠ 0 := hL_pos.ne'
          calc (2001 * kp * N ^ ((1:ℝ)/100) / L) * (60 * kp * L * N ^ (-(49:ℝ)/50 - s.re))
              = 120060 * kp ^ 2 * (N ^ ((1:ℝ)/100) * N ^ (-(49:ℝ)/50 - s.re)) := by field_simp [hL0]; ring
            _ = 120060 * kp ^ 2 * N ^ (-(97:ℝ)/100 - s.re) := by rw [this]
  have hvar_all : ∀ σ : ℝ, 0 ≤ σ →
      ∑ e : BlkIdx K, (qBlk K k e) ^ 2 * (mBlk K e : ℝ) ^ (-2 * σ) ≤
        180 * kp ^ 2 * N ^ (-(24:ℝ)/25 - 2 * σ) := fun σ hσ => by
    refine (blk_var_sum_le hRH hK hkK hσ).trans ?_
    have hL9 : (Real.log (9 * N)) ^ 2 ≤ 4 * L ^ 2 := by nlinarith [hlog9, Real.log_nonneg (show (1:ℝ) ≤ 9 * N by linarith [hb.hN_ge1])]
    calc 45 * (Real.log (9 * N)) ^ 2 * (MBlk K k : ℝ) * q00UB K k * N ^ (-2 * σ)
        ≤ 45 * (4 * L ^ 2) * (kp * N ^ ((1:ℝ)/50) / L) * (kp * N ^ (-(49:ℝ)/50) / L) * N ^ (-2 * σ) := by
          have hM := hqb.hM_le
          have hqU : q00UB K k = kp * N ^ (-(49:ℝ)/50) / L := rfl
          rw [hqU]; gcongr
      _ = 180 * kp ^ 2 * (N ^ ((1:ℝ)/50) * N ^ (-(49:ℝ)/50)) * N ^ (-2 * σ) := by
          have hL0 : L ≠ 0 := hL_pos.ne'; field_simp [hL0]; ring
      _ = 180 * kp ^ 2 * N ^ (-(24:ℝ)/25 - 2 * σ) := by
          rw [← Real.rpow_add hb.hN_pos, mul_assoc, ← Real.rpow_add hb.hN_pos]; congr 2; ring
  have hE1_simpl : ∀ s : ℂ, 1 / 2 + δ0 ≤ s.re → s.re ≤ 1 →
      ‖E1Sum K k s‖ ≤ 10 ^ 26 * kp * L ^ 17 * (Real.log (2 + |s.im|)) ^ 2 *
        N ^ (-(49:ℝ)/50 + (1 / 2 + δ0 - s.re)) := fun s hs_lo hs_hi => by
    have h := E1Sum_crit_bound hRH hK hkK hδ0 hδ1 hs_lo hs_hi
    refine h.trans_eq ?_
    unfold q00UB
    dsimp only [δ0, L, kp, N]
    rw [Real.rpow_add hb.hN_pos]; have hL0 : L ≠ 0 := hL_pos.ne'; field_simp [hL0]
  have hkp_L : kp ≤ L := hkK
  have hs1 : ‖elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r 1‖ ≤
      (Real.exp 2 / N ^ ((5:ℝ)/4)) ^ r := by
    set R1 := N ^ ((5:ℝ)/4)
    have hR1 : 0 < R1 := Real.rpow_pos_of_pos hb.hN_pos _
    have hcb := elemSym_cauchy_bound (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r 1 hR1
    dsimp only at hcb
    have hsplit : ∑ e ∈ Finset.univ \ J, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) =
        E1Sum K k 1 - ∑ e ∈ J, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) := by
      have hs := Finset.sum_sdiff (s₁ := J) (s₂ := Finset.univ)
        (f := fun e => ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)))
        (Finset.subset_univ J)
      unfold E1Sum; exact eq_sub_of_add_eq hs
    have hE1 := hE1_simpl 1 (by simp; linarith) (by simp)
    simp only [Complex.one_re, Complex.one_im, abs_zero, add_zero] at hE1
    have hl2 : (Real.log 2) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by norm_num))
        (Real.log_le_log (by norm_num) (by linarith [hb.hN_ge1, hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)])) 2
    have hE1_bd : R1 * ‖E1Sum K k 1‖ ≤ 1 / 2 := by
      calc R1 * ‖E1Sum K k 1‖
          ≤ N ^ ((5:ℝ)/4) * (10 ^ 26 * kp * L ^ 17 * L ^ 2 * N ^ (-(49:ℝ)/50 + (1 / 2 + δ0 - 1))) :=
            mul_le_mul_of_nonneg_left (hE1.trans (by gcongr)) hR1.le
        _ = 10 ^ 26 * Real.exp 1 * (kp * L ^ 19) * N ^ (-(23:ℝ)/100) := by
            have hpw : N ^ ((5:ℝ)/4) * N ^ (-(49:ℝ)/50 + (1 / 2 + δ0 - 1)) = N ^ δ0 * N ^ (-(23:ℝ)/100) := by
              rw [← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos]; congr 1; ring
            rw [← hN_δ0]; linear_combination 10 ^ 26 * kp * L ^ 19 * hpw
        _ ≤ (1 / 2 * 10 ^ 28) * L ^ 20 * N ^ (-(23:ℝ)/100) := by
            have h1 : 10 ^ 26 * Real.exp 1 ≤ 1 / 2 * 10 ^ 28 := by linarith [Real.exp_one_lt_d9]
            have h2 : kp * L ^ 19 ≤ L ^ 20 := by
              calc kp * L ^ 19 ≤ L * L ^ 19 := mul_le_mul_of_nonneg_right hkp_L (by positivity)
                _ = L ^ 20 := by ring
            have := mul_le_mul h1 h2 (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ (1 / 2) * N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/5) * N ^ (-(23:ℝ)/100) := by gcongr
        _ = (1 / 2) * N ^ (-(1:ℝ)/50) := by
            rw [mul_assoc (1/2), mul_assoc (1/2), ← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos]; congr 2; norm_num
        _ ≤ 1 / 2 := mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by norm_num))
    have hJ_bd : R1 * ‖∑ e ∈ J, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 / 2 := by
      have hj := hJ_sum (sgnBlk K) 1 hbb.2.1 (by simp); simp only [Complex.one_re] at hj
      calc R1 * _ ≤ N ^ ((5:ℝ)/4) * (120060 * kp ^ 2 * N ^ (-(97:ℝ)/100 - 1)) :=
            mul_le_mul_of_nonneg_left hj hR1.le
        _ = 120060 * kp ^ 2 * N ^ (-(18:ℝ)/25) := by
            have : N ^ ((5:ℝ)/4) * N ^ (-(97:ℝ)/100 - 1) = N ^ (-(18:ℝ)/25) := by
              rw [← Real.rpow_add hb.hN_pos]; congr 1; norm_num
            linear_combination 120060 * kp ^ 2 * this
        _ ≤ (1 / 2 * 10 ^ 28) * L ^ 20 * N ^ (-(18:ℝ)/25) := by
            have h1 : (120060 : ℝ) ≤ 1 / 2 * 10 ^ 28 := by norm_num
            have h2 : kp ^ 2 ≤ L ^ 20 := (pow_le_pow_left₀ (by positivity) hkp_L 2).trans (pow_le_pow_right₀ hL_ge1 (by norm_num))
            exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
        _ ≤ (1 / 2) * N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/5) * N ^ (-(18:ℝ)/25) := by gcongr
        _ = (1 / 2) * N ^ (-(51:ℝ)/100) := by
            rw [mul_assoc (1/2), mul_assoc (1/2), ← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos]; congr 2; norm_num
        _ ≤ 1 / 2 := mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by norm_num))
    have hvar_bd : R1 ^ 2 * (∑ e ∈ Finset.univ \ J, ‖((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ^ 2) / 2 ≤ 1 := by
      have hv : ∑ e ∈ Finset.univ \ J, ‖((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ^ 2 ≤
          180 * kp ^ 2 * N ^ (-(24:ℝ)/25 - 2 * 1) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
        have heq : ∑ e : BlkIdx K, ‖((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ^ 2 =
            ∑ e : BlkIdx K, (qBlk K k e) ^ 2 * (mBlk K e : ℝ) ^ (-2 * (1 : ℝ)) :=
          Finset.sum_congr rfl fun e _ => by
            have hm_pos : 0 < mBlk K e := by
              have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqb.hq01 e).1, hbb.2.1 e, mul_one,
              Complex.norm_natCast_cpow_of_pos hm_pos, mul_pow,
              show ((mBlk K e : ℝ) ^ (-(1 : ℂ)).re) ^ 2 = (mBlk K e : ℝ) ^ (-2 * (1 : ℝ)) by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; simp]
        rw [heq]; exact hvar_all 1 (by norm_num)
      have hR1_sq : R1 ^ 2 = N ^ ((5:ℝ)/2) := by
        dsimp only [R1]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.hN_pos.le]; congr 1; norm_num
      calc R1 ^ 2 * _ / 2
          ≤ N ^ ((5:ℝ)/2) * (180 * kp ^ 2 * N ^ (-(24:ℝ)/25 - 2)) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul (le_of_eq hR1_sq) (by simpa [mul_one] using hv)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by norm_num)
        _ = 90 * kp ^ 2 * N ^ (-(23:ℝ)/50) := by
            have : N ^ ((5:ℝ)/2) * N ^ (-(24:ℝ)/25 - 2) = N ^ (-(23:ℝ)/50) := by
              rw [← Real.rpow_add hb.hN_pos]; congr 1; norm_num
            linear_combination 90 * kp ^ 2 * this
        _ ≤ 10 ^ 28 * L ^ 20 * N ^ (-(23:ℝ)/50) := by
            have h1 : (90 : ℝ) ≤ 10 ^ 28 := by norm_num
            have h2 : kp ^ 2 ≤ L ^ 20 := (pow_le_pow_left₀ (by positivity) hkp_L 2).trans (pow_le_pow_right₀ hL_ge1 (by norm_num))
            exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity)
        _ ≤ N ^ ((1:ℝ)/100) * N ^ ((1:ℝ)/5) * N ^ (-(23:ℝ)/50) := by gcongr
        _ = N ^ (-(1:ℝ)/4) := by
            rw [mul_assoc, ← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos]; congr 1; norm_num
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by norm_num)
    have htri : R1 * ‖∑ e ∈ Finset.univ \ J, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 := by
      rw [hsplit]; nlinarith [norm_sub_le (E1Sum K k 1) (∑ e ∈ J, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)))]
    have hexp : Real.exp (R1 * ‖∑ e ∈ Finset.univ \ J, ((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ +
        R1 ^ 2 * (∑ e ∈ Finset.univ \ J, ‖((qBlk K k e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ^ 2) / 2) ≤
        (Real.exp 2) ^ r := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast hr]
    exact hcb.trans ((mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (pow_nonneg hR1.le r))).trans_eq
      (by rw [div_pow, div_eq_inv_mul]))
  have hcrit_common : ∀ (sgn : BlkIdx K → ℝ) (t : ℝ),
      (∀ e, |sgn e| = 1) →
      ‖∑ e : BlkIdx K, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        ((11 / 10 : ℝ) * 10 ^ 26) * kp * L ^ 17 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(49:ℝ)/50) →
      Real.log (2 + |t|) ≤ 24 * (r : ℝ) * L →
      ‖elemSym (mBlk K) sgn (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (10 ^ 31 * kp * (r : ℝ) ^ 2 * L ^ 19 / N ^ ((49:ℝ)/50)) ^ r := by
    intro sgn t hsgn hsum_all hlt
    set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    set R0 : ℝ := N ^ ((49:ℝ)/50) / (10 ^ 30 * kp * (r : ℝ) ^ 2 * L ^ 19)
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hR0 : 0 < R0 := by
      dsimp only [R0]; exact div_pos (Real.rpow_pos_of_pos hb.hN_pos _) (by positivity)
    have hcb := elemSym_cauchy_bound (mBlk K) sgn (qBlk K k) (Finset.univ \ J) r s hR0
    dsimp only at hcb
    have hsplit : ∑ e ∈ Finset.univ \ J, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s) =
        (∑ e : BlkIdx K, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)) -
        ∑ e ∈ J, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s) := by
      have hs := Finset.sum_sdiff (s₁ := J) (s₂ := Finset.univ)
        (f := fun e => ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s))
        (Finset.subset_univ J)
      exact eq_sub_of_add_eq hs
    have hE_bd : R0 * ‖∑ e : BlkIdx K, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤ 1 / 10 := by
      have hlogt_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      have hsum_bd : ‖∑ e : BlkIdx K, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤
          ((11 / 10 : ℝ) * 10 ^ 26) * kp * L ^ 17 * (24 * (r : ℝ) * L) ^ 2 * N ^ (-(49:ℝ)/50) :=
        hsum_all.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogt_nn hlt 2) (by positivity)) (by positivity))
      have hpw : N ^ ((49:ℝ)/50) * N ^ (-(49:ℝ)/50) = 1 := by rw [← Real.rpow_add hb.hN_pos]; norm_num
      calc R0 * _
          ≤ (N ^ ((49:ℝ)/50) / (10 ^ 30 * kp * (r : ℝ) ^ 2 * L ^ 19)) *
              (((11 / 10 : ℝ) * 10 ^ 26) * kp * L ^ 17 * (24 * (r : ℝ) * L) ^ 2 * N ^ (-(49:ℝ)/50)) :=
            mul_le_mul_of_nonneg_left hsum_bd hR0.le
        _ = ((11 / 10 : ℝ) * 576 * 10 ^ 26 / 10 ^ 30) * (N ^ ((49:ℝ)/50) * N ^ (-(49:ℝ)/50)) := by
            have hk0 : kp ≠ 0 := by linarith
            have hr0 : (r : ℝ) ≠ 0 := hr_pos.ne'
            have hL0 : L ≠ 0 := hL_pos.ne'
            field_simp; ring
        _ ≤ 1 / 10 := by rw [hpw]; norm_num
    have hJ_bd : R0 * ‖∑ e ∈ J, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤ 1 / 4 := by
      have hsr : s.re = 1 / 2 + δ0 := by dsimp only [s]; simp
      have hj := hJ_sum sgn s hsgn (by rw [hsr]; linarith)
      rw [hsr] at hj
      have hR0_le : R0 ≤ N ^ ((49:ℝ)/50) / (10 ^ 30 * kp) := by
        dsimp only [R0]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 * L ^ 19 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) (one_le_pow₀ hL_ge1)
        calc 10 ^ 30 * kp = 10 ^ 30 * kp * 1 := (mul_one _).symm
          _ ≤ 10 ^ 30 * kp * ((r : ℝ) ^ 2 * L ^ 19) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
      calc R0 * _ ≤ (N ^ ((49:ℝ)/50) / (10 ^ 30 * kp)) * (120060 * kp ^ 2 * N ^ (-(97:ℝ)/100 - (1 / 2 + δ0))) :=
            mul_le_mul hR0_le hj (norm_nonneg _) (by positivity)
        _ = (120060 / 10 ^ 30) * kp * N ^ (-(49:ℝ)/100 - δ0) := by
            have hpw : N ^ ((49:ℝ)/50) * N ^ (-(97:ℝ)/100 - (1 / 2 + δ0)) = N ^ (-(49:ℝ)/100 - δ0) := by
              rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
            have hk0 : kp ≠ 0 := by linarith
            calc (N ^ ((49:ℝ)/50) / (10 ^ 30 * kp)) * (120060 * kp ^ 2 * N ^ (-(97:ℝ)/100 - (1 / 2 + δ0)))
                = (120060 / 10 ^ 30) * kp * (N ^ ((49:ℝ)/50) * N ^ (-(97:ℝ)/100 - (1 / 2 + δ0))) := by field_simp [hk0]
              _ = (120060 / 10 ^ 30) * kp * N ^ (-(49:ℝ)/100 - δ0) := by rw [hpw]
        _ ≤ 1 * L ^ 20 * N ^ (-(49:ℝ)/100) := by
            have h1 : (120060 / 10 ^ 30 : ℝ) ≤ 1 := by norm_num
            have h2 : kp ≤ L ^ 20 := hkp_L.trans (le_self_pow₀ hL_ge1 (by norm_num))
            have h3 : N ^ (-(49:ℝ)/100 - δ0) ≤ N ^ (-(49:ℝ)/100) := Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith)
            exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) h3 (by positivity) (by positivity)
        _ ≤ 1 * N ^ ((1:ℝ)/5) * N ^ (-(49:ℝ)/100) := by gcongr
        _ = N ^ (-(29:ℝ)/100) := by
            rw [one_mul, ← Real.rpow_add hb.hN_pos]
            exact congrArg₂ (· ^ ·) rfl (by norm_num)
        _ ≤ (10 ^ 28 : ℝ)⁻¹ := by
            rw [show -(29:ℝ)/100 = -((29:ℝ)/100) by ring, Real.rpow_neg hb.hN_pos.le]
            exact inv_anti₀ (by norm_num) (h10_28_N.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by norm_num)))
        _ ≤ 1 / 4 := by norm_num
    have hvar_bd : R0 ^ 2 * (∑ e ∈ Finset.univ \ J, ‖((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ^ 2) / 2 ≤ 1 / 4 := by
      have hv : ∑ e ∈ Finset.univ \ J, ‖((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ^ 2 ≤
          180 * kp ^ 2 * N ^ (-(24:ℝ)/25 - 2 * (1 / 2 + δ0)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
        have hsr : (-s).re = -(1 / 2 + δ0) := by dsimp only [s]; simp
        have heq : ∑ e : BlkIdx K, ‖((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ^ 2 =
            ∑ e : BlkIdx K, (qBlk K k e) ^ 2 * (mBlk K e : ℝ) ^ (-2 * (1 / 2 + δ0)) :=
          Finset.sum_congr rfl fun e _ => by
            have hm_pos : 0 < mBlk K e := by
              have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqb.hq01 e).1, hsgn e, mul_one,
              Complex.norm_natCast_cpow_of_pos hm_pos, mul_pow,
              show ((mBlk K e : ℝ) ^ (-s).re) ^ 2 = (mBlk K e : ℝ) ^ (-2 * (1 / 2 + δ0)) by
                rw [hsr, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring]
        rw [heq]; exact hvar_all (1 / 2 + δ0) (by linarith)
      have hR0_le : R0 ≤ N ^ ((49:ℝ)/50) / (10 ^ 30 * kp) := by
        dsimp only [R0]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have h1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 * L ^ 19 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) (one_le_pow₀ hL_ge1)
        calc 10 ^ 30 * kp = 10 ^ 30 * kp * 1 := (mul_one _).symm
          _ ≤ 10 ^ 30 * kp * ((r : ℝ) ^ 2 * L ^ 19) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
      have hR0_sq : R0 ^ 2 ≤ N ^ ((49:ℝ)/25) / (10 ^ 60 * kp ^ 2) := by
        calc R0 ^ 2 ≤ (N ^ ((49:ℝ)/50) / (10 ^ 30 * kp)) ^ 2 := pow_le_pow_left₀ hR0.le hR0_le 2
          _ = N ^ ((49:ℝ)/25) / (10 ^ 60 * kp ^ 2) := by
              rw [div_pow, ← Real.rpow_natCast (N ^ _) 2, ← Real.rpow_mul hb.hN_pos.le]
              congr 1
              · norm_num; exact congrArg (· ^ ((49:ℝ)/25)) hN_cast
              · ring
      calc R0 ^ 2 * (∑ e ∈ Finset.univ \ J, ‖((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ^ 2) / 2
          ≤ (N ^ ((49:ℝ)/25) / (10 ^ 60 * kp ^ 2)) * (180 * kp ^ 2 * N ^ (-(24:ℝ)/25 - 2 * (1 / 2 + δ0))) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul hR0_sq hv (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by norm_num)
        _ = (90 / 10 ^ 60) * N ^ (-2 * δ0) := by
            have hpw : N ^ ((49:ℝ)/25) * N ^ (-(24:ℝ)/25 - 2 * (1 / 2 + δ0)) = N ^ (-2 * δ0) := by
              rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
            have hk0 : kp ≠ 0 := by linarith
            calc (N ^ ((49:ℝ)/25) / (10 ^ 60 * kp ^ 2)) * (180 * kp ^ 2 * N ^ (-(24:ℝ)/25 - 2 * (1 / 2 + δ0))) / 2
                = (90 / 10 ^ 60) * (N ^ ((49:ℝ)/25) * N ^ (-(24:ℝ)/25 - 2 * (1 / 2 + δ0))) := by field_simp [hk0]; ring
              _ = (90 / 10 ^ 60) * N ^ (-2 * δ0) := by rw [hpw]
        _ ≤ (90 / 10 ^ 60) * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by linarith)) (by norm_num)
        _ ≤ 1 / 4 := by norm_num
    have htri : R0 * ‖∑ e ∈ Finset.univ \ J, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤ 7 / 20 := by
      rw [hsplit]; nlinarith [norm_sub_le (∑ e : BlkIdx K, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s))
        (∑ e ∈ J, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s))]
    have hexp : Real.exp (R0 * ‖∑ e ∈ Finset.univ \ J, ((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ +
        R0 ^ 2 * (∑ e ∈ Finset.univ \ J, ‖((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ^ 2) / 2) ≤
        (10 : ℝ) ^ r := by
      calc _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
        _ ≤ 10 := by linarith [Real.exp_one_lt_d9]
        _ ≤ (10 : ℝ) ^ r := le_self_pow₀ (by norm_num) (by omega)
    exact hcb.trans ((mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (pow_nonneg hR0.le r))).trans_eq
      (by
        rw [← div_eq_inv_mul, ← div_pow]
        congr 1; dsimp only [R0]; field_simp))
  have hcrit_sgn : ∀ t : ℝ, Real.log (2 + |t|) ≤ 24 * (r : ℝ) * L →
      ‖elemSym (mBlk K) (sgnBlk K) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (10 ^ 31 * kp * (r : ℝ) ^ 2 * L ^ 19 / N ^ ((49:ℝ)/50)) ^ r := fun t hlt =>
    hcrit_common (sgnBlk K) t hbb.2.1 (by
      have hE := hE1_simpl (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        mul_one, zero_add] at hE
      rw [show -(49:ℝ)/50 + (1 / 2 + δ0 - (1 / 2 + δ0)) = -(49:ℝ)/50 by ring] at hE
      unfold E1Sum at hE
      have hnn : 0 ≤ kp * L ^ 17 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(49:ℝ)/50) := by positivity
      linarith) hlt
  have hcrit_one : ∀ t : ℝ, N ^ ((1:ℝ)/4) ≤ |t| → Real.log (2 + |t|) ≤ 24 * (r : ℝ) * L →
      ‖elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (10 ^ 31 * kp * (r : ℝ) ^ 2 * L ^ 19 / N ^ ((49:ℝ)/50)) ^ r := fun t htl hlt =>
    hcrit_common (fun _ => 1) t (fun _ => by simp) (by
      set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hid : ∑ e : BlkIdx K, ((qBlk K k e * 1 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s) =
          2 * ((q00Blk K k : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s) - E1Sum K k s := by
        unfold E1Sum; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have h1 : ∑ ab : ↥(QaSet K ×ˢ QbSet K), ((qBlk K k (Sum.inl ab) * 1 : ℝ) : ℂ) * (mBlk K (Sum.inl ab) : ℂ) ^ (-s) =
            ((q00Blk K k : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s) := by
          simp only [qBlk, mBlk]
          rw [Finset.sum_coe_sort (QaSet K ×ˢ QbSet K)
            (fun ab => ((q00Blk K k * Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ) * 1 : ℝ) : ℂ) * ((ab.1 * ab.2 : ℕ) : ℂ) ^ (-s)),
            Finset.sum_product]
          unfold primeSum QaSet QbSet; rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Nat.cast_mul, show ((a : ℂ) * (b : ℂ)) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]]
          simp only [mul_one, Complex.ofReal_mul]; ring
        have hpos_s : ∑ ab : ↥(QaSet K ×ˢ QbSet K), ((qBlk K k (Sum.inl ab) * 1 : ℝ) : ℂ) * (mBlk K (Sum.inl ab) : ℂ) ^ (-s) =
            ∑ ab : ↥(QaSet K ×ˢ QbSet K), ((qBlk K k (Sum.inl ab) * sgnBlk K (Sum.inl ab) : ℝ) : ℂ) * (mBlk K (Sum.inl ab) : ℂ) ^ (-s) := by
          simp [sgnBlk]
        have hneg_s : ∑ p : ↥(Q1Set K), ((qBlk K k (Sum.inr p) * 1 : ℝ) : ℂ) * (mBlk K (Sum.inr p) : ℂ) ^ (-s) =
            -(∑ p : ↥(Q1Set K), ((qBlk K k (Sum.inr p) * sgnBlk K (Sum.inr p) : ℝ) : ℂ) * (mBlk K (Sum.inr p) : ℂ) ^ (-s)) := by
          simp [sgnBlk, Finset.sum_neg_distrib]
        rw [hpos_s, hneg_s]; rw [hpos_s] at h1; linear_combination 2 * h1
      rw [hid]
      have h2K_10k : 10000 ≤ 2 * K := le_trans hb.hK_10k (by omega)
      have hlt2 : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
        linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
          Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |t| by linarith [abs_nonneg t])]
      have hlog16 : Real.log (2 + |t|) + Real.log (8 * ((2 * K : ℕ) : ℝ)) ≤ 8 * L * Real.log (2 + |t|) := by
        have h1 : Real.log (8 * ((2 * K : ℕ) : ℝ)) ≤ L :=
          Real.log_le_log (by positivity) (by push_cast; dsimp only [N]; rw [hb.hN_eq]; nlinarith [hb.hK_ge])
        nlinarith
      have hδ2 : 1 ≤ 1 / δ0 ^ 2 := (le_div_iff₀ (sq_pos_of_pos hδ0)).mpr (by nlinarith)
      have hln2 : 1 ≤ L ^ 2 := one_le_pow₀ hL_ge1
      have hs_re : s.re = 1 / 2 + δ0 := by dsimp only [s]; simp
      have hs_im : s.im = t := by dsimp only [s]; simp
      have hSa_tot : ‖primeSum K (2 * K) s‖ ≤ (10 ^ 9 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by
        set Ma := mainTerm K (2 * K) ((K : ℝ) ^ (-(1:ℝ)/2)) s
        have h1 : ‖Ma‖ ≤ 432 := (mainTerm_norm_bound hb.hK_10k (s := s) (by rw [hs_re]; linarith) (by rw [hs_re]; linarith)).trans (by
          have hK_re : (K : ℝ) ^ (1 - s.re) ≤ N ^ ((1:ℝ)/4) := by
            rw [hs_re]
            refine (Real.rpow_le_rpow_of_exponent_le (by linarith [hb.hK_ge]) (by linarith : 1 - (1 / 2 + δ0) ≤ 1 / 2)).trans_eq ?_
            dsimp only [N]; rw [hb.hN_eq, ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hb.hK_pos.le]; norm_num
          have hden : N ^ ((1:ℝ)/4) ≤ 1 + |s.im| := by rw [hs_im]; linarith
          calc 432 * (K : ℝ) ^ (1 - s.re) / (1 + |s.im|) ≤ 432 * N ^ ((1:ℝ)/4) / N ^ ((1:ℝ)/4) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hK_re (by norm_num))
                  (Real.rpow_pos_of_pos hb.hN_pos _) hden
            _ = 432 := mul_div_cancel_right₀ 432 (Real.rpow_pos_of_pos hb.hN_pos _).ne')
        have h2 : ‖primeSum K (2 * K) s - Ma‖ ≤ (32 * 10 ^ 7 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by
          have hp := primeSum_approx_explicit hRH hb.hK_10k hδ0 hδ1 (s := s) (by rw [hs_re]; linarith) (by rw [hs_re]; linarith)
          dsimp only at hp; refine hp.trans ?_
          have hK_0 : (K : ℝ) ^ (1 / 2 + δ0 - s.re) = 1 := by rw [hs_re, sub_self, Real.rpow_zero]
          have hl8 : Real.log (8 * (K : ℝ)) ≤ L :=
            Real.log_le_log (by linarith [hb.hK_pos]) (by dsimp only [N]; rw [hb.hN_eq]; nlinarith [hb.hK_ge])
          have hls : Real.log (2 + |s.im|) + Real.log (8 * (K : ℝ)) ≤ 8 * L * Real.log (2 + |t|) := by
            rw [hs_im]
            exact (add_le_add le_rfl (Real.log_le_log (by linarith [hb.hK_pos]) (by push_cast; linarith [hb.hK_pos]))).trans hlog16
          rw [hK_0, mul_one]
          have hnn1 : 0 ≤ Real.log (8 * (K : ℝ)) := Real.log_nonneg (by linarith [hb.hK_ge])
          have hnn2 : 0 ≤ Real.log (2 + |s.im|) + Real.log (8 * (K : ℝ)) := by
            exact add_nonneg (Real.log_nonneg (by linarith [abs_nonneg s.im])) hnn1
          calc _ ≤ (4 * 10 ^ 7 / δ0 ^ 2) * L * (8 * L * Real.log (2 + |t|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hl8 (by positivity)) hls hnn2 (by positivity)
            _ = _ := by ring
        have htri := norm_add_le Ma (primeSum K (2 * K) s - Ma); rw [add_sub_cancel] at htri
        have h432 : (432 : ℝ) ≤ (864 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by
          have := mul_le_mul (mul_le_mul hδ2 hln2 (by norm_num) (by positivity)) hlt2 (by norm_num) (by positivity)
          calc (432 : ℝ) = 864 * (1 * 1 * (1 / 2)) := by norm_num
            _ ≤ 864 * (1 / δ0 ^ 2 * L ^ 2 * Real.log (2 + |t|)) := mul_le_mul_of_nonneg_left this (by norm_num)
            _ = (864 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by ring
        have hnn : 0 ≤ L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2 := by positivity
        calc ‖primeSum K (2 * K) s‖ ≤ 432 + (32 * 10 ^ 7 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by linarith
          _ ≤ (864 + 32 * 10 ^ 7 : ℝ) * (L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := by
              linarith [show (864 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) +
                (32 * 10 ^ 7 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) =
                (864 + 32 * 10 ^ 7) * (L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) by ring]
          _ ≤ 10 ^ 9 * (L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = (10 ^ 9 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by ring
      have hSb_tot : ‖primeSum (2 * K) (4 * K) s‖ ≤ (2 * 10 ^ 9 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by
        set Mb := mainTerm (2 * K) (4 * K) (((2 * K : ℕ) : ℝ) ^ (-(1:ℝ)/2)) s
        have hm := mainTerm_norm_bound (L := 2 * K) h2K_10k (s := s) (by rw [hs_re]; linarith) (by rw [hs_re]; linarith)
        rw [show 2 * (2 * K) = 4 * K by ring] at hm
        have h1 : ‖Mb‖ ≤ 864 := hm.trans (by
          have hK_re : ((2 * K : ℕ) : ℝ) ^ (1 - s.re) ≤ 2 * N ^ ((1:ℝ)/4) := by
            rw [hs_re]
            push_cast; rw [Real.mul_rpow (by norm_num) hb.hK_pos.le]
            exact mul_le_mul (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : 1 - (1 / 2 + δ0) ≤ 1))
              ((Real.rpow_le_rpow_of_exponent_le (by linarith [hb.hK_ge]) (by linarith : 1 - (1 / 2 + δ0) ≤ 1 / 2)).trans_eq
                (by dsimp only [N]; rw [hb.hN_eq, ← Real.rpow_natCast (K : ℝ) 2, ← Real.rpow_mul hb.hK_pos.le]; norm_num))
              (by positivity) (by norm_num)
          have hden : N ^ ((1:ℝ)/4) ≤ 1 + |s.im| := by rw [hs_im]; linarith
          calc 432 * ((2 * K : ℕ) : ℝ) ^ (1 - s.re) / (1 + |s.im|) ≤ 432 * (2 * N ^ ((1:ℝ)/4)) / N ^ ((1:ℝ)/4) :=
                div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hK_re (by norm_num))
                  (Real.rpow_pos_of_pos hb.hN_pos _) hden
            _ = 864 := by rw [show 432 * (2 * N ^ ((1:ℝ)/4)) = 864 * N ^ ((1:ℝ)/4) by ring]; exact mul_div_cancel_right₀ 864 (Real.rpow_pos_of_pos hb.hN_pos _).ne')
        have h2 : ‖primeSum (2 * K) (4 * K) s - Mb‖ ≤ (64 * 10 ^ 7 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by
          have hp := primeSum_approx_explicit hRH (L := 2 * K) h2K_10k hδ0 hδ1 (s := s) (by rw [hs_re]; linarith) (by rw [hs_re]; linarith)
          rw [show 2 * (2 * K) = 4 * K by ring] at hp; dsimp only at hp; refine hp.trans ?_
          have hK_0 : ((2 * K : ℕ) : ℝ) ^ (1 / 2 + δ0 - s.re) = 1 := by rw [hs_re, sub_self, Real.rpow_zero]
          have hl16 : Real.log (8 * ((2 * K : ℕ) : ℝ)) ≤ L :=
            Real.log_le_log (by positivity) (by push_cast; dsimp only [N]; rw [hb.hN_eq]; nlinarith [hb.hK_ge])
          rw [hK_0, mul_one, hs_im]
          have hnn1 : 0 ≤ Real.log (8 * ((2 * K : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith [hb.hK_ge])
          have hnn2 : 0 ≤ Real.log (2 + |t|) + Real.log (8 * ((2 * K : ℕ) : ℝ)) := by
            exact add_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) hnn1
          calc _ ≤ (4 * 10 ^ 7 / δ0 ^ 2) * L * (8 * L * Real.log (2 + |t|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hl16 (by positivity)) hlog16 hnn2 (by positivity)
            _ ≤ (64 * 10 ^ 7 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by
                have hnn : 0 ≤ L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2 := by positivity
                calc _ = 32 * 10 ^ 7 * (L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := by ring
                  _ ≤ 64 * 10 ^ 7 * (L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hnn
                  _ = _ := by ring
        have htri := norm_add_le Mb (primeSum (2 * K) (4 * K) s - Mb); rw [add_sub_cancel] at htri
        have h864 : (864 : ℝ) ≤ (1728 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by
          have := mul_le_mul (mul_le_mul hδ2 hln2 (by norm_num) (by positivity)) hlt2 (by norm_num) (by positivity)
          calc (864 : ℝ) = 1728 * (1 * 1 * (1 / 2)) := by norm_num
            _ ≤ 1728 * (1 / δ0 ^ 2 * L ^ 2 * Real.log (2 + |t|)) := mul_le_mul_of_nonneg_left this (by norm_num)
            _ = (1728 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by ring
        have hnn : 0 ≤ L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2 := by positivity
        calc ‖primeSum (2 * K) (4 * K) s‖ ≤ 864 + (64 * 10 ^ 7 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by linarith
          _ ≤ (1728 + 64 * 10 ^ 7 : ℝ) * (L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := by
              linarith [show (1728 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) +
                (64 * 10 ^ 7 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) =
                (1728 + 64 * 10 ^ 7) * (L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) by ring]
          _ ≤ 2 * 10 ^ 9 * (L ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = (2 * 10 ^ 9 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|) := by ring
      have hE := hE1_simpl s (by rw [hs_re]) (by rw [hs_re]; linarith)
      rw [hs_re, hs_im, show -(49:ℝ)/50 + (1 / 2 + δ0 - (1 / 2 + δ0)) = -(49:ℝ)/50 by ring] at hE
      have hprod_bd : ‖2 * ((q00Blk K k : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s)‖ ≤
          ((1 / 10 : ℝ) * 10 ^ 26) * kp * L ^ 17 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(49:ℝ)/50) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (by unfold q00Blk; positivity)]
        have hln10 : L ^ 7 ≤ L ^ 17 := pow_le_pow_right₀ hL_ge1 (by norm_num)
        calc 2 * q00Blk K k * (‖primeSum K (2 * K) s‖ * ‖primeSum (2 * K) (4 * K) s‖)
            ≤ 2 * (kp * N ^ (-(49:ℝ)/50) / L) *
                (((10 ^ 9 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|)) *
                 ((2 * 10 ^ 9 / δ0 ^ 2) * L ^ 2 * Real.log (2 + |t|))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hqb.hq00_le (by norm_num))
                (mul_le_mul hSa_tot hSb_tot (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
          _ = (4 * 10 ^ 18) * (kp * L ^ 7 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(49:ℝ)/50)) := by
              dsimp only [δ0]; have hL0 : L ≠ 0 := hL_pos.ne'; field_simp [hL0]; ring
          _ ≤ ((1 / 10 : ℝ) * 10 ^ 26) * (kp * L ^ 17 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(49:ℝ)/50)) :=
              mul_le_mul (by norm_num)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hln10 (by positivity)) (sq_nonneg _)) (by positivity))
                (by positivity) (by positivity)
          _ = _ := by ring
      calc ‖2 * ((q00Blk K k : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s) - E1Sum K k s‖
          ≤ ‖2 * ((q00Blk K k : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s)‖ + ‖E1Sum K k s‖ :=
            norm_sub_le _ _
        _ ≤ _ := by linarith
    ) hlt
  have htriv_half : ∀ (sgn : BlkIdx K → ℝ) (s : ℂ), (∀ e, |sgn e| = 1) → 1 / 2 ≤ s.re →
      ‖elemSym (mBlk K) sgn (qBlk K k) (Finset.univ \ J) r s‖ ≤ (3 * kp / L * N ^ (-(12:ℝ)/25)) ^ r := fun sgn s hsgn hs => by
    refine (elemSym_trivial_bound _ _ _ _ _ _).trans ?_
    have hsum : ∑ e ∈ Finset.univ \ J, ‖((qBlk K k e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤
        3 * kp / L * N ^ (-(12:ℝ)/25) :=
      calc _ ≤ ∑ e : BlkIdx K, qBlk K k e * N ^ (-(1:ℝ)/2) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _).trans
              (Finset.sum_le_sum fun e _ => by
                have hm_pos : 0 < mBlk K e := by
                  have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqb.hq01 e).1, hsgn e, mul_one,
                  Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re]
                exact mul_le_mul_of_nonneg_left
                  ((Real.rpow_le_rpow_of_nonpos hb.hN_pos (hbb.1 e).1 (by linarith)).trans
                    (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith))) (hqb.hq01 e).1)
        _ = (∑ e : BlkIdx K, qBlk K k e) * N ^ (-(1:ℝ)/2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * (kp * N ^ ((1:ℝ)/50) / L)) * N ^ (-(1:ℝ)/2) :=
            mul_le_mul_of_nonneg_right (hqb.hsum_all.trans (mul_le_mul_of_nonneg_left hqb.hM_le (by norm_num))) (by positivity)
        _ = 3 * kp / L * N ^ (-(12:ℝ)/25) := by
            rw [show 3 * (kp * N ^ ((1:ℝ)/50) / L) * N ^ (-(1:ℝ)/2) =
              3 * kp / L * (N ^ ((1:ℝ)/50) * N ^ (-(1:ℝ)/2)) by ring, ← Real.rpow_add hb.hN_pos]
            congr 1; exact congrArg₂ (· ^ ·) rfl (by norm_num)
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum r) (by positivity)).trans
      (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
  have htriv_one : ‖elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r 1‖ ≤ (3 * kp / L * N ^ (-(49:ℝ)/50)) ^ r := by
    refine (elemSym_trivial_bound _ _ _ _ _ _).trans ?_
    have hsum : ∑ e ∈ Finset.univ \ J, ‖((qBlk K k e * 1 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ≤
        3 * kp / L * N ^ (-(49:ℝ)/50) :=
      calc _ ≤ ∑ e : BlkIdx K, qBlk K k e * N ^ (-(1:ℝ)) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _).trans
              (Finset.sum_le_sum fun e _ => by
                have hm_pos : 0 < mBlk K e := by
                  have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
                rw [mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hqb.hq01 e).1,
                  Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re, Complex.one_re]
                exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb.hN_pos (hbb.1 e).1 (by norm_num)) (hqb.hq01 e).1)
        _ = (∑ e : BlkIdx K, qBlk K k e) * N ^ (-(1:ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * (kp * N ^ ((1:ℝ)/50) / L)) * N ^ (-(1:ℝ)) :=
            mul_le_mul_of_nonneg_right (hqb.hsum_all.trans (mul_le_mul_of_nonneg_left hqb.hM_le (by norm_num))) (by positivity)
        _ = 3 * kp / L * N ^ (-(49:ℝ)/50) := by
            rw [show 3 * (kp * N ^ ((1:ℝ)/50) / L) * N ^ (-(1:ℝ)) =
              3 * kp / L * (N ^ ((1:ℝ)/50) * N ^ (-(1:ℝ))) by ring, ← Real.rpow_add hb.hN_pos]
            congr 1; exact congrArg₂ (· ^ ·) rfl (by norm_num)
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum r) (by positivity)).trans
      (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
  exact ⟨hs1, hcrit_sgn, hcrit_one, htriv_half, htriv_one⟩

end BH04
end
