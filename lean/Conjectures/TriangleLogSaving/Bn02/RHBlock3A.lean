import Mathlib
import Conjectures.TriangleLogSaving.Bn02.RHBlock2
import Conjectures.TriangleLogSaving.Bn02.RHBlockCrit2

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

structure ElemSymBlkProps (K : ℕ) (ε : ℝ) (J : Finset (BlkIdx K)) (r : ℕ) : Prop where
  hs1 : ‖elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1‖ ≤
      (Real.exp 2 / ((K ^ 2 : ℕ) : ℝ) ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε)) ^ r
  hcrit_sgn : ∀ t : ℝ, Real.log (2 + |t|) ≤ 24 * (r : ℝ) * Real.log ((K ^ 2 : ℕ) : ℝ) →
      ‖elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r
        (((1 / 2 + ε / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Real.exp 3 * (r : ℝ) / ((K ^ 2 : ℕ) : ℝ) ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε)) ^ r
  hcrit_one : ∀ t : ℝ, ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/4) ≤ |t| →
      Real.log (2 + |t|) ≤ 24 * (r : ℝ) * Real.log ((K ^ 2 : ℕ) : ℝ) →
      ‖elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r
        (((1 / 2 + ε / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Real.exp 3 * (r : ℝ) / ((K ^ 2 : ℕ) : ℝ) ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε)) ^ r
  htriv_half : ∀ (sgn : BlkIdx K → ℝ) (s : ℂ), (∀ e, |sgn e| = 1) → 1 / 2 ≤ s.re →
      ‖elemSym (mBlk K) sgn (qBlk K ε) (Finset.univ \ J) r s‖ ≤
        (3 * ((K ^ 2 : ℕ) : ℝ) ^ (-(1:ℝ)/10 - ε)) ^ r
  htriv_one : ‖elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r 1‖ ≤
      (3 * ((K ^ 2 : ℕ) : ℝ) ^ (-(3:ℝ)/5 - ε)) ^ r

set_option maxHeartbeats 1200000 in
lemma elemSym_blk_bounds (hRH : RiemannHypothesis) {K : ℕ} {ε : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hK_eps : (10 : ℝ) ^ 29 / (ε / 20) ^ 6 * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 14 ≤
      ((K ^ 2 : ℕ) : ℝ) ^ (ε / 10))
    {J : Finset (BlkIdx K)} (hJ : J.card ≤ D0Blk K ε) {r : ℕ} (hr : 1 ≤ r) :
    ElemSymBlkProps K ε J r := by
  have hb := aBox_bounds hK
  have hqb := q_bounds hRH hK hε0 hε1
  have hbb := blk_basic_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set δ0 : ℝ := ε / 20
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hδ0 : 0 < δ0 := by dsimp only [δ0]; linarith
  have hδ1 : δ0 ≤ 1 / 4 := by dsimp only [δ0]; linarith
  have hD0_le : (D0Blk K ε : ℝ) ≤ 2001 * N ^ ((1:ℝ)/5 - ε) := by
    unfold D0Blk
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2000 * N ^ ((1:ℝ)/5 - ε) by positivity)
    have h2 : 1 ≤ N ^ ((1:ℝ)/5 - ε) := Real.one_le_rpow hb.hN_ge1 (by linarith)
    change (⌈2000 * N ^ ((1:ℝ)/5 - ε)⌉₊ : ℝ) < 2000 * N ^ ((1:ℝ)/5 - ε) + 1 at h1; linarith
  have hlog9 : Real.log (9 * N) ≤ 2 * Real.log N := by
    have : 9 * N ≤ N ^ 2 := by nlinarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
    have := Real.log_le_log (by linarith [hb.hN_pos]) this; rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hqmax : ∀ e : BlkIdx K, qBlk K ε e ≤ 15 * N ^ (-(3:ℝ)/5 - ε) * (Real.log (9 * N)) ^ 2 := fun e => by
    have hlog9_ge1 : 1 ≤ Real.log (9 * N) := by linarith [hb.hlogN, Real.log_le_log hb.hN_pos (by linarith [hb.hN_pos] : N ≤ 9 * N)]
    have hq00 := hqb.hq00_le
    cases e with
    | inl ab =>
      refine (hqb.hq0_pt ab).trans ?_
      have : 0 ≤ N ^ (-(3:ℝ)/5 - ε) * (Real.log (9 * N)) ^ 2 := by positivity
      calc q00Blk K ε * (Real.log (9 * N)) ^ 2 ≤ N ^ (-(3:ℝ)/5 - ε) * (Real.log (9 * N)) ^ 2 := by gcongr
        _ ≤ _ := by linarith
    | inr p =>
      have hsq : Real.log (9 * N) ≤ (Real.log (9 * N)) ^ 2 := by nlinarith
      calc qBlk K ε (Sum.inr p) ≤ 15 * q00Blk K ε * Real.log (9 * N) := hqb.hq1_pt p
        _ ≤ 15 * N ^ (-(3:ℝ)/5 - ε) * (Real.log (9 * N)) ^ 2 := by gcongr
  have hJ_sum : ∀ (sgn : BlkIdx K → ℝ) (s : ℂ), (∀ e, |sgn e| = 1) → 0 ≤ s.re →
      ‖∑ e ∈ J, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤
        30015 * 4 * (Real.log N) ^ 2 * N ^ (-(2:ℝ)/5 - 2 * ε - s.re) := fun sgn s hsgn hsr => by
    calc _ ≤ ∑ e ∈ J, qBlk K ε e * (mBlk K e : ℝ) ^ (-s.re) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
          have hm_pos : 0 < mBlk K e := by
            have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqb.hq01 e).1, hsgn e, mul_one,
            Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re]
      _ ≤ ∑ _e ∈ J, (15 * N ^ (-(3:ℝ)/5 - ε) * (2 * Real.log N) ^ 2) * N ^ (-s.re) :=
          Finset.sum_le_sum fun e _ => mul_le_mul ((hqmax e).trans (by
            have : 0 ≤ Real.log (9 * N) := Real.log_nonneg (by linarith [hb.hN_ge1]); gcongr))
            (Real.rpow_le_rpow_of_nonpos hb.hN_pos (hbb.1 e).1 (by linarith)) (by positivity) (by positivity)
      _ = (J.card : ℝ) * (60 * (Real.log N) ^ 2 * N ^ (-(3:ℝ)/5 - ε - s.re)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; congr 1
          have hpw : N ^ (-(3:ℝ)/5 - ε) * N ^ (-s.re) = N ^ (-(3:ℝ)/5 - ε - s.re) := by
            rw [← Real.rpow_add hb.hN_pos]; congr 1
          linear_combination 60 * (Real.log N) ^ 2 * hpw
      _ ≤ (2001 * N ^ ((1:ℝ)/5 - ε)) * (60 * (Real.log N) ^ 2 * N ^ (-(3:ℝ)/5 - ε - s.re)) :=
          mul_le_mul_of_nonneg_right ((show (J.card : ℝ) ≤ D0Blk K ε by exact_mod_cast hJ).trans hD0_le) (by positivity)
      _ = 30015 * 4 * (Real.log N) ^ 2 * N ^ (-(2:ℝ)/5 - 2 * ε - s.re) := by
          have : N ^ ((1:ℝ)/5 - ε) * N ^ (-(3:ℝ)/5 - ε - s.re) = N ^ (-(2:ℝ)/5 - 2 * ε - s.re) := by
            rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
          linear_combination 120060 * (Real.log N) ^ 2 * this
  have hlog_pow_14 : (10 : ℝ) ^ 28 / δ0 ^ 6 * (Real.log N) ^ 14 ≤ N ^ (ε / 10) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num : (10:ℝ)^28 ≤ 10^29) (pow_pos hδ0 6).le)
      (by positivity)).trans hK_eps
  have hconst_N : (10 : ℝ) ^ 6 * (Real.log N) ^ 2 ≤ N ^ ((1:ℝ)/10) := by
    have hδ6 : 1 ≤ 1 / δ0 ^ 6 := (le_div_iff₀ (pow_pos hδ0 6)).mpr (by
      simpa using pow_le_one₀ hδ0.le (by linarith : δ0 ≤ 1))
    have hln : (Real.log N) ^ 2 ≤ (Real.log N) ^ 14 := pow_le_pow_right₀ hlogN_ge1 (by norm_num)
    have h10 : (10 : ℝ) ^ 6 ≤ 10 ^ 28 / δ0 ^ 6 := by
      calc (10 : ℝ) ^ 6 ≤ 10 ^ 28 * 1 := by norm_num
        _ ≤ 10 ^ 28 * (1 / δ0 ^ 6) := mul_le_mul_of_nonneg_left hδ6 (by norm_num)
        _ = 10 ^ 28 / δ0 ^ 6 := by ring
    exact (mul_le_mul h10 hln (by positivity) (by positivity)).trans
      (hlog_pow_14.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith)))
  have hs1 : ‖elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1‖ ≤
      (Real.exp 2 / N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε)) ^ r := by
    set R1 := N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε)
    have hR1 : 0 < R1 := Real.rpow_pos_of_pos hb.hN_pos _
    have hcb := elemSym_cauchy_bound (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1 hR1
    dsimp only at hcb
    have hsplit : ∑ e ∈ Finset.univ \ J, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) =
        E1Sum K ε 1 - ∑ e ∈ J, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) := by
      have hs := Finset.sum_sdiff (s₁ := J) (s₂ := Finset.univ)
        (f := fun e => ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)))
        (Finset.subset_univ J)
      unfold E1Sum
      exact eq_sub_of_add_eq hs
    have hE1 := E1Sum_crit_bound hRH hK hε0 hε1 hδ0 hδ1 (s := 1) (by simp; linarith) (by simp)
    simp only [Complex.one_re, Complex.one_im, abs_zero, add_zero] at hE1
    have hl2 : (Real.log 2) ^ 2 ≤ (Real.log N) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) (Real.log_le_log (by norm_num) (by linarith [hb.hN_ge1, hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)])) 2
    have hE1_bd : R1 * ‖E1Sum K ε 1‖ ≤ 1 / 2 := by
      calc R1 * ‖E1Sum K ε 1‖
          ≤ N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε) *
              ((10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log N) ^ 2 * N ^ (-(3:ℝ)/5 - ε + (1 / 2 + δ0 - 1))) :=
            mul_le_mul_of_nonneg_left (hE1.trans (by gcongr)) hR1.le
        _ = (10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 14 * N ^ (-(3:ℝ)/10 - ε / 20) := by
            dsimp only [δ0]
            have : N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε) * N ^ (-(3:ℝ)/5 - ε + (1 / 2 + ε / 20 - 1)) =
                N ^ (-(3:ℝ)/10 - ε / 20) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
            linear_combination (10 ^ 26 / (ε / 20) ^ 6) * (Real.log N) ^ 14 * this
        _ ≤ (1 / 2) * (10 ^ 29 / δ0 ^ 6 * (Real.log N) ^ 14) * N ^ (-(3:ℝ)/10 - ε / 20) := by
            have hnn : 0 ≤ (Real.log N) ^ 14 * N ^ (-(3:ℝ)/10 - ε / 20) / δ0 ^ 6 := by positivity
            calc (10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 14 * N ^ (-(3:ℝ)/10 - ε / 20)
                = (10 ^ 26 : ℝ) * ((Real.log N) ^ 14 * N ^ (-(3:ℝ)/10 - ε / 20) / δ0 ^ 6) := by ring
              _ ≤ (1 / 2 * 10 ^ 29 : ℝ) * ((Real.log N) ^ 14 * N ^ (-(3:ℝ)/10 - ε / 20) / δ0 ^ 6) :=
                  mul_le_mul_of_nonneg_right (by norm_num) hnn
              _ = (1 / 2) * (10 ^ 29 / δ0 ^ 6 * (Real.log N) ^ 14) * N ^ (-(3:ℝ)/10 - ε / 20) := by ring
        _ ≤ (1 / 2) * N ^ (ε / 10) * N ^ (-(3:ℝ)/10 - ε / 20) := by gcongr
        _ = (1 / 2) * N ^ (-(3:ℝ)/10 + ε / 20) := by rw [mul_assoc, ← Real.rpow_add hb.hN_pos]; congr 2; ring
        _ ≤ 1 / 2 := mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by linarith))
    have hJ_bd : R1 * ‖∑ e ∈ J, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 / 2 := by
      have hj := hJ_sum (sgnBlk K) 1 hbb.2.1 (by simp); simp only [Complex.one_re] at hj
      calc R1 * _ ≤ N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε) * (30015 * 4 * (Real.log N) ^ 2 * N ^ (-(2:ℝ)/5 - 2 * ε - 1)) :=
            mul_le_mul_of_nonneg_left hj hR1.le
        _ = (30015 * 4 * (Real.log N) ^ 2) * N ^ (-(3:ℝ)/5 - (11:ℝ)/10 * ε) := by
            have : N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε) * N ^ (-(2:ℝ)/5 - 2 * ε - 1) = N ^ (-(3:ℝ)/5 - (11:ℝ)/10 * ε) := by
              rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
            linear_combination 30015 * 4 * (Real.log N) ^ 2 * this
        _ ≤ ((1 / 2 : ℝ) * (10 ^ 6 * (Real.log N) ^ 2)) * N ^ (-(3:ℝ)/5 - (11:ℝ)/10 * ε) :=
            mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Real.log N)]) (by positivity)
        _ ≤ (1 / 2) * N ^ ((1:ℝ)/10) * N ^ (-(3:ℝ)/5 - (11:ℝ)/10 * ε) := by gcongr
        _ = (1 / 2) * N ^ (-(1:ℝ)/2 - (11:ℝ)/10 * ε) := by rw [mul_assoc, ← Real.rpow_add hb.hN_pos]; congr 2; ring
        _ ≤ 1 / 2 := mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by linarith))
    have hvar_bd : R1 ^ 2 * (∑ e ∈ Finset.univ \ J, ‖((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ^ 2) / 2 ≤ 1 := by
      have hv : ∑ e ∈ Finset.univ \ J, ‖((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ^ 2 ≤
          45 * (Real.log (9 * N)) ^ 2 * N ^ (-(1:ℝ)/5 - 2 * ε - 2 * 1) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
        have heq : ∑ e : BlkIdx K, ‖((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ^ 2 =
            ∑ e : BlkIdx K, (qBlk K ε e) ^ 2 * (mBlk K e : ℝ) ^ (-2 * (1 : ℝ)) :=
          Finset.sum_congr rfl fun e _ => by
            have hm_pos : 0 < mBlk K e := by
              have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqb.hq01 e).1, hbb.2.1 e, mul_one,
              Complex.norm_natCast_cpow_of_pos hm_pos, mul_pow,
              show ((mBlk K e : ℝ) ^ (-(1 : ℂ)).re) ^ 2 = (mBlk K e : ℝ) ^ (-2 * (1 : ℝ)) by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; simp]
        rw [heq]; exact blk_var_sum_le hRH hK hε0 hε1 (by norm_num)
      have hR1_sq : R1 ^ 2 = N ^ ((8:ℝ)/5 + (9:ℝ)/5 * ε) := by
        dsimp only [R1]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.hN_pos.le]; congr 1; ring
      calc R1 ^ 2 * _ / 2
          ≤ N ^ ((8:ℝ)/5 + (9:ℝ)/5 * ε) * (45 * (2 * Real.log N) ^ 2 * N ^ (-(1:ℝ)/5 - 2 * ε - 2)) / 2 := by
            have hlog9_nn : 0 ≤ Real.log (9 * N) := Real.log_nonneg (by linarith [hb.hN_ge1])
            have hv' : ∑ e ∈ Finset.univ \ J, ‖((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ^ 2 ≤
                45 * (Real.log (9 * N)) ^ 2 * N ^ (-(1:ℝ)/5 - 2 * ε - 2) := by
              simpa [mul_one] using hv
            have h2 : 45 * (Real.log (9 * N)) ^ 2 * N ^ (-(1:ℝ)/5 - 2 * ε - 2) ≤
                45 * (2 * Real.log N) ^ 2 * N ^ (-(1:ℝ)/5 - 2 * ε - 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog9_nn hlog9 2) (by norm_num))
                (Real.rpow_nonneg hb.hN_pos.le _)
            exact div_le_div_of_nonneg_right
              (mul_le_mul (le_of_eq hR1_sq) (hv'.trans h2)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Real.rpow_nonneg hb.hN_pos.le _)) (by norm_num)
        _ = (90 * (Real.log N) ^ 2) * N ^ (-(3:ℝ)/5 - ε / 5) := by
            have : N ^ ((8:ℝ)/5 + (9:ℝ)/5 * ε) * N ^ (-(1:ℝ)/5 - 2 * ε - 2) = N ^ (-(3:ℝ)/5 - ε / 5) := by
              rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
            linear_combination 90 * (Real.log N) ^ 2 * this
        _ ≤ (10 ^ 6 * (Real.log N) ^ 2) * N ^ (-(3:ℝ)/5 - ε / 5) := by gcongr; norm_num
        _ ≤ N ^ ((1:ℝ)/10) * N ^ (-(3:ℝ)/5 - ε / 5) := by gcongr
        _ = N ^ (-(1:ℝ)/2 - ε / 5) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by linarith)
    have htri : R1 * ‖∑ e ∈ Finset.univ \ J, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ≤ 1 := by
      rw [hsplit]; nlinarith [norm_sub_le (E1Sum K ε 1) (∑ e ∈ J, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)))]
    have hexp : Real.exp (R1 * ‖∑ e ∈ Finset.univ \ J, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ +
        R1 ^ 2 * (∑ e ∈ Finset.univ \ J, ‖((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ^ 2) / 2) ≤
        (Real.exp 2) ^ r := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast hr]
    exact hcb.trans ((mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (pow_nonneg hR1.le r))).trans_eq
      (by rw [div_pow, div_eq_inv_mul]))
  have hcrit_common : ∀ (sgn : BlkIdx K → ℝ) (t : ℝ),
      (∀ e, |sgn e| = 1) →
      ‖∑ e : BlkIdx K, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        ((11 / 10 : ℝ) * 10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) →
      Real.log (2 + |t|) ≤ 24 * (r : ℝ) * Real.log N →
      ‖elemSym (mBlk K) sgn (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (Real.exp 3 * (r : ℝ) / N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε)) ^ r := by
    intro sgn t hsgn hsum_all hlt
    set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    set R0 : ℝ := N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε) / (r : ℝ)
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
    have hR0 : 0 < R0 := div_pos (Real.rpow_pos_of_pos hb.hN_pos _) hr_pos
    have hcb := elemSym_cauchy_bound (mBlk K) sgn (qBlk K ε) (Finset.univ \ J) r s hR0
    dsimp only at hcb
    have hsplit : ∑ e ∈ Finset.univ \ J, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s) =
        (∑ e : BlkIdx K, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)) -
        ∑ e ∈ J, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s) := by
      have hs := Finset.sum_sdiff (s₁ := J) (s₂ := Finset.univ)
        (f := fun e => ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s))
        (Finset.subset_univ J)
      exact eq_sub_of_add_eq hs
    have hE_bd : R0 * ‖∑ e : BlkIdx K, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤ (r : ℝ) := by
      have hlogt_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      have hsum_bd : ‖∑ e : BlkIdx K, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤
          ((11 / 10 : ℝ) * 10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (24 * (r : ℝ) * Real.log N) ^ 2 * N ^ (-(3:ℝ)/5 - ε) :=
        hsum_all.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogt_nn hlt 2) (by positivity)) (by positivity))
      have hpw : N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε) * N ^ (-(3:ℝ)/5 - ε) = N ^ (-(ε / 10)) := by
        rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
      have hr0 : (r : ℝ) ≠ 0 := hr_pos.ne'
      have hd0 : δ0 ^ 6 ≠ 0 := (pow_pos hδ0 6).ne'
      calc R0 * _
          ≤ (N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε) / (r : ℝ)) *
              (((11 / 10 : ℝ) * 10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (24 * (r : ℝ) * Real.log N) ^ 2 * N ^ (-(3:ℝ)/5 - ε)) :=
            mul_le_mul_of_nonneg_left hsum_bd hR0.le
        _ = ((11 / 10 : ℝ) * 576 * 10 ^ 26 / δ0 ^ 6 * (Real.log N) ^ 14 * N ^ (-(ε / 10))) * (r : ℝ) := by
            rw [← hpw]
            field_simp
            ring
        _ ≤ 1 * (r : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ hr_pos.le
            have h1 : (11 / 10 : ℝ) * 576 * 10 ^ 26 / δ0 ^ 6 * (Real.log N) ^ 14 ≤ N ^ (ε / 10) :=
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (by norm_num : ((11 / 10 : ℝ) * 576 * 10 ^ 26 : ℝ) ≤ 10 ^ 29) (pow_pos hδ0 6).le)
                (by positivity)).trans hK_eps
            calc _ ≤ N ^ (ε / 10) * N ^ (-(ε / 10)) :=
                  mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hb.hN_pos.le _)
              _ = 1 := by rw [← Real.rpow_add hb.hN_pos]; norm_num
        _ = (r : ℝ) := one_mul _
    have hJ_bd : R0 * ‖∑ e ∈ J, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤ 1 := by
      have hsr : s.re = 1 / 2 + δ0 := by dsimp only [s]; simp
      have hj := hJ_sum sgn s hsgn (by rw [hsr]; linarith)
      rw [hsr] at hj
      have hR0_le : R0 ≤ N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε) := div_le_self (by positivity) (by exact_mod_cast hr)
      calc R0 * _ ≤ N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε) *
              (30015 * 4 * (Real.log N) ^ 2 * N ^ (-(2:ℝ)/5 - 2 * ε - (1 / 2 + δ0))) :=
            mul_le_mul hR0_le hj (norm_nonneg _) (by positivity)
        _ = (30015 * 4 * (Real.log N) ^ 2) * N ^ (-(3:ℝ)/10 - (11:ℝ)/10 * ε - δ0) := by
            have hpw : N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε) * N ^ (-(2:ℝ)/5 - 2 * ε - (1 / 2 + δ0)) =
                N ^ (-(3:ℝ)/10 - (11:ℝ)/10 * ε - δ0) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
            linear_combination 30015 * 4 * (Real.log N) ^ 2 * hpw
        _ ≤ (10 ^ 6 * (Real.log N) ^ 2) * N ^ (-(3:ℝ)/10 - (11:ℝ)/10 * ε - δ0) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by norm_num : (30015 * 4 : ℝ) ≤ 10 ^ 6) (sq_nonneg _))
              (Real.rpow_nonneg hb.hN_pos.le _)
        _ ≤ N ^ ((1:ℝ)/10) * N ^ (-(3:ℝ)/10 - (11:ℝ)/10 * ε - δ0) :=
            mul_le_mul_of_nonneg_right hconst_N (by positivity)
        _ = N ^ (-(1:ℝ)/5 - (11:ℝ)/10 * ε - δ0) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by linarith)
    have hvar_bd : R0 ^ 2 * (∑ e ∈ Finset.univ \ J, ‖((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ^ 2) / 2 ≤ 1 := by
      have hv : ∑ e ∈ Finset.univ \ J, ‖((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ^ 2 ≤
          45 * (Real.log (9 * N)) ^ 2 * N ^ (-(1:ℝ)/5 - 2 * ε - 2 * (1 / 2 + δ0)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
        have hsr : (-s).re = -(1 / 2 + δ0) := by dsimp only [s]; simp
        have heq : ∑ e : BlkIdx K, ‖((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ^ 2 =
            ∑ e : BlkIdx K, (qBlk K ε e) ^ 2 * (mBlk K e : ℝ) ^ (-2 * (1 / 2 + δ0)) :=
          Finset.sum_congr rfl fun e _ => by
            have hm_pos : 0 < mBlk K e := by
              have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqb.hq01 e).1, hsgn e, mul_one,
              Complex.norm_natCast_cpow_of_pos hm_pos, mul_pow,
              show ((mBlk K e : ℝ) ^ (-s).re) ^ 2 = (mBlk K e : ℝ) ^ (-2 * (1 / 2 + δ0)) by
                rw [hsr, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring]
        rw [heq]; exact blk_var_sum_le hRH hK hε0 hε1 (by linarith)
      have hR0_sq : R0 ^ 2 ≤ N ^ ((6:ℝ)/5 + (9:ℝ)/5 * ε) := by
        calc R0 ^ 2 ≤ (N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε)) ^ 2 :=
              pow_le_pow_left₀ hR0.le (div_le_self (by positivity) (by exact_mod_cast hr)) 2
          _ = N ^ ((6:ℝ)/5 + (9:ℝ)/5 * ε) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hb.hN_pos.le]; congr 1; ring
      have hlog9_nn : 0 ≤ Real.log (9 * N) := Real.log_nonneg (by linarith [hb.hN_ge1])
      calc R0 ^ 2 * (∑ e ∈ Finset.univ \ J, ‖((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ^ 2) / 2
          ≤ N ^ ((6:ℝ)/5 + (9:ℝ)/5 * ε) * (45 * (2 * Real.log N) ^ 2 * N ^ (-(1:ℝ)/5 - 2 * ε - 2 * (1 / 2 + δ0))) / 2 :=
            div_le_div_of_nonneg_right (mul_le_mul hR0_sq
              (hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog9_nn hlog9 2) (by norm_num)) (by positivity)))
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.rpow_nonneg hb.hN_pos.le _)) (by norm_num)
        _ = (90 * (Real.log N) ^ 2) * N ^ (-(ε / 5) - 2 * δ0) := by
            have hpw : N ^ ((6:ℝ)/5 + (9:ℝ)/5 * ε) * N ^ (-(1:ℝ)/5 - 2 * ε - 2 * (1 / 2 + δ0)) =
                N ^ (-(ε / 5) - 2 * δ0) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
            linear_combination 90 * (Real.log N) ^ 2 * hpw
        _ ≤ (10 ^ 28 / δ0 ^ 6 * (Real.log N) ^ 14) * N ^ (-(ε / 5) - 2 * δ0) := by
            have hδ6 : 1 ≤ 1 / δ0 ^ 6 := (le_div_iff₀ (pow_pos hδ0 6)).mpr (by
              simpa using pow_le_one₀ hδ0.le (by linarith : δ0 ≤ 1))
            have hln : (Real.log N) ^ 2 ≤ (Real.log N) ^ 14 := pow_le_pow_right₀ hlogN_ge1 (by norm_num)
            have h90 : (90 : ℝ) ≤ 10 ^ 28 / δ0 ^ 6 := by
              calc (90 : ℝ) ≤ 10 ^ 28 * 1 := by norm_num
                _ ≤ 10 ^ 28 * (1 / δ0 ^ 6) := mul_le_mul_of_nonneg_left hδ6 (by norm_num)
                _ = 10 ^ 28 / δ0 ^ 6 := by ring
            exact mul_le_mul_of_nonneg_right (mul_le_mul h90 hln (by positivity) (by positivity)) (by positivity)
        _ ≤ N ^ (ε / 10) * N ^ (-(ε / 5) - 2 * δ0) := mul_le_mul_of_nonneg_right hlog_pow_14 (by positivity)
        _ = N ^ (-(ε / 10) - 2 * δ0) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by linarith)
    have htri : R0 * ‖∑ e ∈ Finset.univ \ J, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤ (r : ℝ) + 1 := by
      rw [hsplit]; nlinarith [norm_sub_le (∑ e : BlkIdx K, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s))
        (∑ e ∈ J, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s))]
    have hexp : Real.exp (R0 * ‖∑ e ∈ Finset.univ \ J, ((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ +
        R0 ^ 2 * (∑ e ∈ Finset.univ \ J, ‖((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ^ 2) / 2) ≤
        (Real.exp 3) ^ r := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      nlinarith [show (1 : ℝ) ≤ r by exact_mod_cast hr]
    exact hcb.trans ((mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (pow_nonneg hR0.le r))).trans_eq
      (by
        rw [← div_eq_inv_mul, ← div_pow]
        congr 1; dsimp only [R0]; field_simp))
  have hcrit_sgn : ∀ t : ℝ, Real.log (2 + |t|) ≤ 24 * (r : ℝ) * Real.log N →
      ‖elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Real.exp 3 * (r : ℝ) / N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε)) ^ r := fun t hlt =>
    hcrit_common (sgnBlk K) t hbb.2.1 (by
      have hE := E1Sum_crit_bound hRH hK hε0 hε1 hδ0 hδ1
        (s := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp; linarith)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        mul_one, zero_add] at hE
      rw [show -(3:ℝ)/5 - ε + (1 / 2 + δ0 - (1 / 2 + δ0)) = -(3:ℝ)/5 - ε by ring,
        show ((K ^ 2 : ℕ) : ℝ) = N from rfl] at hE
      unfold E1Sum at hE
      have hnn : 0 ≤ (Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) / δ0 ^ 6 := by positivity
      calc ‖∑ e : BlkIdx K, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ (10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) := hE
        _ = (10 ^ 26 : ℝ) * ((Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) / δ0 ^ 6) := by ring
        _ ≤ ((11 / 10 : ℝ) * 10 ^ 26) * ((Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) / δ0 ^ 6) :=
            mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = ((11 / 10 : ℝ) * 10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) := by ring) hlt
  have hcrit_one : ∀ t : ℝ, N ^ ((1:ℝ)/4) ≤ |t| → Real.log (2 + |t|) ≤ 24 * (r : ℝ) * Real.log N →
      ‖elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (Real.exp 3 * (r : ℝ) / N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε)) ^ r := fun t htl hlt =>
    hcrit_common (fun _ => 1) t (fun _ => by simp) (by
      set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hid : ∑ e : BlkIdx K, ((qBlk K ε e * 1 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s) =
          2 * ((q00Blk K ε : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s) - E1Sum K ε s := by
        unfold E1Sum; rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        have h1 : ∑ ab : ↥(QaSet K ×ˢ QbSet K), ((qBlk K ε (Sum.inl ab) * 1 : ℝ) : ℂ) * (mBlk K (Sum.inl ab) : ℂ) ^ (-s) =
            ((q00Blk K ε : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s) := by
          simp only [qBlk, mBlk]
          rw [Finset.sum_coe_sort (QaSet K ×ˢ QbSet K)
            (fun ab => ((q00Blk K ε * Real.log (ab.1 : ℝ) * Real.log (ab.2 : ℝ) * 1 : ℝ) : ℂ) * ((ab.1 * ab.2 : ℕ) : ℂ) ^ (-s)),
            Finset.sum_product]
          unfold primeSum QaSet QbSet; rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Nat.cast_mul, show ((a : ℂ) * (b : ℂ)) ^ (-s) = (a : ℂ) ^ (-s) * (b : ℂ) ^ (-s) by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]]
          simp only [mul_one, Complex.ofReal_mul]; ring
        have hpos_s : ∑ ab : ↥(QaSet K ×ˢ QbSet K), ((qBlk K ε (Sum.inl ab) * 1 : ℝ) : ℂ) * (mBlk K (Sum.inl ab) : ℂ) ^ (-s) =
            ∑ ab : ↥(QaSet K ×ˢ QbSet K), ((qBlk K ε (Sum.inl ab) * sgnBlk K (Sum.inl ab) : ℝ) : ℂ) * (mBlk K (Sum.inl ab) : ℂ) ^ (-s) := by
          simp [sgnBlk]
        have hneg_s : ∑ p : ↥(Q1Set K), ((qBlk K ε (Sum.inr p) * 1 : ℝ) : ℂ) * (mBlk K (Sum.inr p) : ℂ) ^ (-s) =
            -(∑ p : ↥(Q1Set K), ((qBlk K ε (Sum.inr p) * sgnBlk K (Sum.inr p) : ℝ) : ℂ) * (mBlk K (Sum.inr p) : ℂ) ^ (-s)) := by
          simp [sgnBlk, Finset.sum_neg_distrib]
        rw [hpos_s, hneg_s]; rw [hpos_s] at h1; linear_combination 2 * h1
      rw [hid]
      have h2K_10k : 10000 ≤ 2 * K := le_trans hb.hK_10k (by omega)
      have hlog16 : Real.log (2 + |t|) + Real.log (8 * ((2 * K : ℕ) : ℝ)) ≤ 8 * Real.log N * Real.log (2 + |t|) := by
        have h1 : Real.log (8 * ((2 * K : ℕ) : ℝ)) ≤ Real.log N :=
          Real.log_le_log (by positivity) (by push_cast; dsimp only [N]; rw [hb.hN_eq]; nlinarith [hb.hK_ge])
        have h2 : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
          linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
            Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |t| by linarith [abs_nonneg t])]
        nlinarith
      have hlt2 : (1 / 2 : ℝ) ≤ Real.log (2 + |t|) := by
        linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
          Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |t| by linarith [abs_nonneg t])]
      have hδ2 : 1 ≤ 1 / δ0 ^ 2 := (le_div_iff₀ (sq_pos_of_pos hδ0)).mpr (by nlinarith)
      have hln2 : 1 ≤ (Real.log N) ^ 2 := one_le_pow₀ hlogN_ge1
      have hs_re : s.re = 1 / 2 + δ0 := by dsimp only [s]; simp
      have hs_im : s.im = t := by dsimp only [s]; simp
      have hSa_tot : ‖primeSum K (2 * K) s‖ ≤ (10 ^ 9 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by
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
        have h2 : ‖primeSum K (2 * K) s - Ma‖ ≤ (32 * 10 ^ 7 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by
          have hp := primeSum_approx_explicit hRH hb.hK_10k hδ0 hδ1 (s := s) (by rw [hs_re]; linarith) (by rw [hs_re]; linarith)
          dsimp only at hp; refine hp.trans ?_
          have hK_0 : (K : ℝ) ^ (1 / 2 + δ0 - s.re) = 1 := by rw [hs_re, sub_self, Real.rpow_zero]
          have hl8 : Real.log (8 * (K : ℝ)) ≤ Real.log N :=
            Real.log_le_log (by linarith [hb.hK_pos]) (by dsimp only [N]; rw [hb.hN_eq]; nlinarith [hb.hK_ge])
          have hls : Real.log (2 + |s.im|) + Real.log (8 * (K : ℝ)) ≤ 8 * Real.log N * Real.log (2 + |t|) := by
            rw [hs_im]
            exact (add_le_add le_rfl (Real.log_le_log (by linarith [hb.hK_pos]) (by push_cast; linarith [hb.hK_pos]))).trans hlog16
          rw [hK_0, mul_one]
          have hnn1 : 0 ≤ Real.log (8 * (K : ℝ)) := Real.log_nonneg (by linarith [hb.hK_ge])
          have hnn2 : 0 ≤ Real.log (2 + |s.im|) + Real.log (8 * (K : ℝ)) :=
            by exact add_nonneg (Real.log_nonneg (by linarith [abs_nonneg s.im])) hnn1
          calc _ ≤ (4 * 10 ^ 7 / δ0 ^ 2) * Real.log N * (8 * Real.log N * Real.log (2 + |t|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hl8 (by positivity)) hls hnn2 (by positivity)
            _ = _ := by ring
        have htri := norm_add_le Ma (primeSum K (2 * K) s - Ma); rw [add_sub_cancel] at htri
        have h432 : (432 : ℝ) ≤ (864 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by
          have := mul_le_mul (mul_le_mul hδ2 hln2 (by norm_num) (by positivity)) hlt2 (by norm_num) (by positivity)
          calc (432 : ℝ) = 864 * (1 * 1 * (1 / 2)) := by norm_num
            _ ≤ 864 * (1 / δ0 ^ 2 * (Real.log N) ^ 2 * Real.log (2 + |t|)) := mul_le_mul_of_nonneg_left this (by norm_num)
            _ = (864 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by ring
        have hnn : 0 ≤ (Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2 := by positivity
        calc ‖primeSum K (2 * K) s‖ ≤ 432 + (32 * 10 ^ 7 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by linarith
          _ ≤ (864 + 32 * 10 ^ 7 : ℝ) * ((Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := by
              linarith [show (864 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) +
                (32 * 10 ^ 7 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) =
                (864 + 32 * 10 ^ 7) * ((Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) by ring]
          _ ≤ 10 ^ 9 * ((Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = (10 ^ 9 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by ring
      have hSb_tot : ‖primeSum (2 * K) (4 * K) s‖ ≤ (2 * 10 ^ 9 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by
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
        have h2 : ‖primeSum (2 * K) (4 * K) s - Mb‖ ≤ (64 * 10 ^ 7 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by
          have hp := primeSum_approx_explicit hRH (L := 2 * K) h2K_10k hδ0 hδ1 (s := s) (by rw [hs_re]; linarith) (by rw [hs_re]; linarith)
          rw [show 2 * (2 * K) = 4 * K by ring] at hp; dsimp only at hp; refine hp.trans ?_
          have hK_0 : ((2 * K : ℕ) : ℝ) ^ (1 / 2 + δ0 - s.re) = 1 := by rw [hs_re, sub_self, Real.rpow_zero]
          have hl16 : Real.log (8 * ((2 * K : ℕ) : ℝ)) ≤ Real.log N :=
            Real.log_le_log (by positivity) (by push_cast; dsimp only [N]; rw [hb.hN_eq]; nlinarith [hb.hK_ge])
          rw [hK_0, mul_one, hs_im]
          have hnn1 : 0 ≤ Real.log (8 * ((2 * K : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith [hb.hK_ge])
          have hnn2 : 0 ≤ Real.log (2 + |t|) + Real.log (8 * ((2 * K : ℕ) : ℝ)) :=
            by exact add_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) hnn1
          calc _ ≤ (4 * 10 ^ 7 / δ0 ^ 2) * Real.log N * (8 * Real.log N * Real.log (2 + |t|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hl16 (by positivity)) hlog16 hnn2 (by positivity)
            _ ≤ (64 * 10 ^ 7 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by
                have hnn : 0 ≤ (Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2 := by positivity
                calc _ = 32 * 10 ^ 7 * ((Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := by ring
                  _ ≤ 64 * 10 ^ 7 * ((Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hnn
                  _ = _ := by ring
        have htri := norm_add_le Mb (primeSum (2 * K) (4 * K) s - Mb); rw [add_sub_cancel] at htri
        have h864 : (864 : ℝ) ≤ (1728 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by
          have := mul_le_mul (mul_le_mul hδ2 hln2 (by norm_num) (by positivity)) hlt2 (by norm_num) (by positivity)
          calc (864 : ℝ) = 1728 * (1 * 1 * (1 / 2)) := by norm_num
            _ ≤ 1728 * (1 / δ0 ^ 2 * (Real.log N) ^ 2 * Real.log (2 + |t|)) := mul_le_mul_of_nonneg_left this (by norm_num)
            _ = (1728 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by ring
        have hnn : 0 ≤ (Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2 := by positivity
        calc ‖primeSum (2 * K) (4 * K) s‖ ≤ 864 + (64 * 10 ^ 7 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by linarith
          _ ≤ (1728 + 64 * 10 ^ 7 : ℝ) * ((Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := by
              linarith [show (1728 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) +
                (64 * 10 ^ 7 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) =
                (1728 + 64 * 10 ^ 7) * ((Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) by ring]
          _ ≤ 2 * 10 ^ 9 * ((Real.log N) ^ 2 * Real.log (2 + |t|) / δ0 ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = (2 * 10 ^ 9 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|) := by ring
      have hE := E1Sum_crit_bound hRH hK hε0 hε1 hδ0 hδ1 (s := s) (by rw [hs_re]) (by rw [hs_re]; linarith)
      rw [hs_re, hs_im, show -(3:ℝ)/5 - ε + (1 / 2 + δ0 - (1 / 2 + δ0)) = -(3:ℝ)/5 - ε by ring,
        show ((K ^ 2 : ℕ) : ℝ) = N from rfl] at hE
      have hprod_bd : ‖2 * ((q00Blk K ε : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s)‖ ≤
          ((1 / 10 : ℝ) * 10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (by unfold q00Blk; positivity)]
        have hδ4_6 : 1 / δ0 ^ 4 ≤ 1 / δ0 ^ 6 :=
          one_div_le_one_div_of_le (pow_pos hδ0 6) (by
            calc δ0 ^ 6 = δ0 ^ 4 * δ0 ^ 2 := by ring
              _ ≤ δ0 ^ 4 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ0.le (by linarith)) (pow_nonneg hδ0.le 4)
              _ = δ0 ^ 4 := mul_one _)
        have hln4 : (Real.log N) ^ 4 ≤ (Real.log N) ^ 12 := pow_le_pow_right₀ hlogN_ge1 (by norm_num)
        calc 2 * q00Blk K ε * (‖primeSum K (2 * K) s‖ * ‖primeSum (2 * K) (4 * K) s‖)
            ≤ 2 * N ^ (-(3:ℝ)/5 - ε) *
                (((10 ^ 9 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|)) *
                 ((2 * 10 ^ 9 / δ0 ^ 2) * (Real.log N) ^ 2 * Real.log (2 + |t|))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hqb.hq00_le (by norm_num))
                (mul_le_mul hSa_tot hSb_tot (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
          _ = (4 * 10 ^ 18) * ((Real.log N) ^ 4 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) * (1 / δ0 ^ 4)) := by ring
          _ ≤ ((1 / 10 : ℝ) * 10 ^ 26) * ((Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) * (1 / δ0 ^ 6)) :=
              mul_le_mul (by norm_num) (mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hln4 (sq_nonneg _)) (by positivity)) hδ4_6 (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = ((1 / 10 : ℝ) * 10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) := by ring
      calc ‖2 * ((q00Blk K ε : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s) - E1Sum K ε s‖
          ≤ ‖2 * ((q00Blk K ε : ℝ) : ℂ) * (primeSum K (2 * K) s * primeSum (2 * K) (4 * K) s)‖ + ‖E1Sum K ε s‖ :=
            norm_sub_le _ _
        _ ≤ ((1 / 10 : ℝ) * 10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) +
            (10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) :=
            by exact add_le_add hprod_bd hE
        _ = ((11 / 10 : ℝ) * 10 ^ 26 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |t|)) ^ 2 * N ^ (-(3:ℝ)/5 - ε) := by ring
    ) hlt
  have htriv_half : ∀ (sgn : BlkIdx K → ℝ) (s : ℂ), (∀ e, |sgn e| = 1) → 1 / 2 ≤ s.re →
      ‖elemSym (mBlk K) sgn (qBlk K ε) (Finset.univ \ J) r s‖ ≤ (3 * N ^ (-(1:ℝ)/10 - ε)) ^ r := fun sgn s hsgn hs => by
    refine (elemSym_trivial_bound _ _ _ _ _ _).trans ?_
    have hsum : ∑ e ∈ Finset.univ \ J, ‖((qBlk K ε e * sgn e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-s)‖ ≤
        3 * N ^ (-(1:ℝ)/10 - ε) :=
      calc _ ≤ ∑ e : BlkIdx K, qBlk K ε e * N ^ (-(1:ℝ)/2) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _).trans
              (Finset.sum_le_sum fun e _ => by
                have hm_pos : 0 < mBlk K e := by
                  have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqb.hq01 e).1, hsgn e, mul_one,
                  Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re]
                exact mul_le_mul_of_nonneg_left
                  ((Real.rpow_le_rpow_of_nonpos hb.hN_pos (hbb.1 e).1 (by linarith)).trans
                    (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith))) (hqb.hq01 e).1)
        _ = (∑ e : BlkIdx K, qBlk K ε e) * N ^ (-(1:ℝ)/2) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * N ^ ((2:ℝ)/5 - ε)) * N ^ (-(1:ℝ)/2) :=
            mul_le_mul_of_nonneg_right (hqb.hsum_all.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))) (by positivity)
        _ = 3 * N ^ (-(1:ℝ)/10 - ε) := by rw [mul_assoc, ← Real.rpow_add hb.hN_pos]; congr 2; ring
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum r) (by positivity)).trans
      (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
  have htriv_one : ‖elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r 1‖ ≤ (3 * N ^ (-(3:ℝ)/5 - ε)) ^ r := by
    refine (elemSym_trivial_bound _ _ _ _ _ _).trans ?_
    have hsum : ∑ e ∈ Finset.univ \ J, ‖((qBlk K ε e * 1 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ≤
        3 * N ^ (-(3:ℝ)/5 - ε) :=
      calc _ ≤ ∑ e : BlkIdx K, qBlk K ε e * N ^ (-(1:ℝ)) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => norm_nonneg _).trans
              (Finset.sum_le_sum fun e _ => by
                have hm_pos : 0 < mBlk K e := by
                  have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
                rw [mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hqb.hq01 e).1,
                  Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re, Complex.one_re]
                exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb.hN_pos (hbb.1 e).1 (by norm_num)) (hqb.hq01 e).1)
        _ = (∑ e : BlkIdx K, qBlk K ε e) * N ^ (-(1:ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (3 * N ^ ((2:ℝ)/5 - ε)) * N ^ (-(1:ℝ)) :=
            mul_le_mul_of_nonneg_right (hqb.hsum_all.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))) (by positivity)
        _ = 3 * N ^ (-(3:ℝ)/5 - ε) := by rw [mul_assoc, ← Real.rpow_add hb.hN_pos]; congr 2; ring
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) hsum r) (by positivity)).trans
      (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r))
  exact ⟨hs1, hcrit_sgn, hcrit_one, htriv_half, htriv_one⟩


end BN02
end
