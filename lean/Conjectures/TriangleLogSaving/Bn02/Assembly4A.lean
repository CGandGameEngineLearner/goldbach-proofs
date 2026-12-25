import Mathlib
import Conjectures.TriangleLogSaving.Bn02.Assembly2A
import Conjectures.TriangleLogSaving.Bn02.RHBlock3A

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

def blkR_sel (K : ℕ) (ω : BlkIdx K → Bool) : Finset ℕ :=
  ((Finset.univ : Finset (↥(QaSet K ×ˢ QbSet K))).filter (fun ab => ω (Sum.inl ab) = true)).image
    (fun ab => ab.1.1 * ab.1.2)

def blkL_sqf (K : ℕ) (ω : BlkIdx K → Bool) : ℂ → ℂ := fun z =>
  ∑ e : BlkIdx K, Complex.log (1 + ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z))

def blkL_pow2 (K : ℕ) (ω : BlkIdx K → Bool) : ℂ → ℂ := fun z =>
  -∑ m ∈ blkR_sel K ω, Complex.log (1 - ((m ^ 2 : ℕ) : ℂ) ^ (-z))

set_option maxHeartbeats 1200000 in
lemma blk_L_sqf_pow2_delta0 (hRH : RiemannHypothesis) {K k : ℕ} {ε δ C_ζ B1_prev : ℝ}
    {ω : BlkIdx K → Bool}
    (hK_exp : Real.exp 20000 ≤ (K : ℝ))
    (ht : BlkThresholds K k ε δ C_ζ B1_prev)
    (hA_le_N : ∀ β : ℝ, ε / 40 ≤ β → (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * C_ζ *
      ((18 * Real.exp 1 * (Real.exp 1 * (⌈40 / ε⌉₊ : ℝ)) ^ 2) ^ ⌈40 / ε⌉₊) *
      (1 / (ε / 20)) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2 ≤ ((K ^ 2 : ℕ) : ℝ) ^ β)
    (hconst_le_A : ∀ c : ℝ, 0 ≤ c → c ≤ (10 : ℝ) ^ 50 → c ≤ (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * max 1 B1_prev * C_ζ *
      ((18 * Real.exp 1 * (Real.exp 1 * (⌈40 / ε⌉₊ : ℝ)) ^ 2) ^ ⌈40 / ε⌉₊) *
      (1 / (ε / 20)) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2)
    (hcard_ω_N : ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) ≤ 3 * ((K ^ 2 : ℕ) : ℝ) ^ ((2:ℝ)/5 - ε))
    (hgood3 : |∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K ε) e ω| <
      (1 / 10 : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ (-(4:ℝ)/5)) :
    let h_sqf := hSqf (mBlk K) (sgnBlk K) ω
    let R_sel := blkR_sel K ω
    let L_sqf := blkL_sqf K ω
    let L_pow2 := blkL_pow2 K ω
    let N : ℝ := ((K ^ 2 : ℕ) : ℝ)
    (∀ z : ℂ, 1 / 5 < z.re → AnalyticAt ℂ L_sqf z ∧ Complex.exp (L_sqf z) = LSeries (fun n => (h_sqf n : ℂ)) z) ∧
    (hPow2 R_sel 1 = 1 ∧ (∀ n, 0 ≤ hPow2 R_sel n) ∧ (∀ n, 2 ≤ n → n < (K ^ 2) ^ 2 → hPow2 R_sel n = 0) ∧
      Summable (fun n : ℕ => hPow2 R_sel n / (n : ℝ) ^ ((1:ℝ)/5)) ∧
      ∑' n : ℕ, hPow2 R_sel n / (n : ℝ) ^ ((1:ℝ)/5) ≤ Real.exp (2 * (R_sel.card : ℝ) * N ^ (-(2:ℝ)/5)) ∧
      ∀ s : ℂ, 1 / 5 < s.re → LSeriesSummable (fun n => (hPow2 R_sel n : ℂ)) s ∧
        LSeries (fun n => (hPow2 R_sel n : ℂ)) s = ∏ m ∈ R_sel, (1 - ((m ^ 2 : ℕ) : ℂ) ^ (-s))⁻¹) ∧
    (∀ z : ℂ, 1 / 5 < z.re → AnalyticAt ℂ L_pow2 z ∧ Complex.exp (L_pow2 z) = LSeries (fun n => (hPow2 R_sel n : ℂ)) z ∧
      ‖L_pow2 z‖ ≤ 6 * N ^ ((2:ℝ)/5 - ε - 2 * z.re)) ∧
    (L_sqf 1 = ((L_sqf 1).re : ℂ)) ∧
    (L_pow2 1 = ((L_pow2 1).re : ℂ)) ∧
    (∀ z : ℂ, 1 / 5 < z.re →
      ‖L_sqf z - ∑ e : BlkIdx K, ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z)‖ ≤
        6 * N ^ ((2:ℝ)/5 - ε - 2 * z.re)) ∧
    (6 * N ^ (-(4:ℝ)/5 - ε) ≤ (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5)) ∧
    |(L_sqf 1).re + (L_pow2 1).re| ≤ (1 / 2 : ℝ) * N ^ (-(4:ℝ)/5) ∧
    (R_sel.card : ℝ) ≤ 3 * N ^ ((2:ℝ)/5 - ε) := by
  have hb := aBox_bounds hK_exp
  have hqb := q_bounds hRH hK_exp ht.hε0 ht.hε1
  have hbb := blk_basic_bounds hK_exp
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set α : ℝ := ε / 40
  set B1 : ℝ := max 1 B1_prev
  set δ0 : ℝ := ε / 20
  set m_mom : ℕ := ⌈40 / ε⌉₊
  set C_m : ℝ := (18 * Real.exp 1 * (Real.exp 1 * (m_mom : ℝ)) ^ 2) ^ m_mom
  set A_big : ℝ := (10 : ℝ) ^ 50 * (2 : ℝ) ^ (k + 8) * B1 * C_ζ * C_m * (1 / δ0) ^ (20 : ℕ) * ((k : ℝ) + 20) ^ 2
  have hN_pos : 0 < N := hb.hN_pos
  have hN_ge1 : 1 ≤ N := hb.hN_ge1
  have hε0 := ht.hε0; have hε1 := ht.hε1; have hK_eps := ht.hK_eps
  let h_sqf : ArithmeticFunction ℝ := hSqf (mBlk K) (sgnBlk K) ω
  let R_sel : Finset ℕ := blkR_sel K ω
  let L_sqf : ℂ → ℂ := blkL_sqf K ω
  let L_pow2 : ℂ → ℂ := blkL_pow2 K ω
  have hm_ge2 : ∀ e : BlkIdx K, 2 ≤ mBlk K e := fun e => by
    have : (2 : ℝ) ≤ (mBlk K e : ℝ) := (by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)] : (2:ℝ) ≤ N).trans (hbb.1 e).1
    exact_mod_cast this
  have hsqf_term_small : ∀ (e : BlkIdx K) (z : ℂ), 1 / 5 < z.re →
      ‖((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z)‖ ≤ (mBlk K e : ℝ) ^ (-z.re) := fun e z _ => by
    have hm_pos : 0 < mBlk K e := by have := hm_ge2 e; omega
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re]
    cases ω e
    · simp; positivity
    · simp [hbb.2.1 e]
  have hsqf_small_half : ∀ (e : BlkIdx K) (z : ℂ), 1 / 5 < z.re →
      ‖((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z)‖ ≤ 1 / 2 := fun e z hz => by
    refine (hsqf_term_small e z hz).trans ?_
    refine (Real.rpow_le_rpow_of_nonpos hN_pos (hbb.1 e).1 (by linarith)).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith : -z.re ≤ -(1:ℝ)/5)).trans ?_
    rw [show (-(1:ℝ)/5 : ℝ) = -((1:ℝ)/5) by ring, Real.rpow_neg hN_pos.le, one_div (2 : ℝ)]
    exact inv_anti₀ (by norm_num) ((hconst_le_A 2 (by norm_num) (by norm_num)).trans (hA_le_N _ (by dsimp only [α]; linarith)))
  have hL_sqf_an : ∀ z : ℂ, 1 / 5 < z.re →
      AnalyticAt ℂ L_sqf z ∧ Complex.exp (L_sqf z) = LSeries (fun n => (h_sqf n : ℂ)) z := fun z hz => by
    have hLS := LSeries_hSqf hm_ge2 (sgnBlk K) ω z
    have hterm_slit : ∀ e : BlkIdx K, 1 + ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z) ∈ Complex.slitPlane := fun e => by
      left; have hs := hsqf_small_half e z hz
      have hre : -‖((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z)‖ ≤
          (((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z)).re :=
        (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _)
      simp only [Complex.add_re, Complex.one_re]; linarith
    have han : AnalyticAt ℂ L_sqf z := by
      dsimp only [L_sqf, blkL_sqf]
      refine Finset.analyticAt_fun_sum _ fun e _ => ?_
      have hm0 : (mBlk K e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm_ge2 e; omega)
      have hcpow : AnalyticAt ℂ (fun w : ℂ => (mBlk K e : ℂ) ^ (-w)) z :=
        (by
          have : (fun w : ℂ => (mBlk K e : ℂ) ^ (-w)) = fun w => Complex.exp (Complex.log (mBlk K e : ℂ) * (-w)) := by
            ext w; rw [Complex.cpow_def_of_ne_zero hm0]
          rw [this]
          exact (analyticAt_const.mul analyticAt_id.neg).cexp)
      exact (analyticAt_const.add (analyticAt_const.mul hcpow)).clog (hterm_slit e)
    have hexp : Complex.exp (L_sqf z) = LSeries (fun n => (h_sqf n : ℂ)) z := by
      rw [hLS.2]; dsimp only [L_sqf, blkL_sqf]; rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun e _ => Complex.exp_log (Complex.slitPlane_ne_zero (hterm_slit e))
    exact ⟨han, hexp⟩
  have hR_mem : ∀ m ∈ R_sel, K ^ 2 ≤ m := fun m hm => by
    rcases Finset.mem_image.mp hm with ⟨ab, _, rfl⟩
    have ha := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).1).1).1
    have hb' := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_product.mp ab.2).2).1).1
    nlinarith
  have hR_card : (R_sel.card : ℝ) ≤ 3 * N ^ ((2:ℝ)/5 - ε) := by
    have h1 : R_sel.card ≤ (Finset.univ.filter (fun ab : ↥(QaSet K ×ˢ QbSet K) => ω (Sum.inl ab) = true)).card :=
      Finset.card_image_le
    have h2 : (Finset.univ.filter (fun ab : ↥(QaSet K ×ˢ QbSet K) => ω (Sum.inl ab) = true)).card ≤
        (Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card := by
      calc _ = ((Finset.univ.filter (fun ab : ↥(QaSet K ×ˢ QbSet K) => ω (Sum.inl ab) = true)).image Sum.inl).card :=
            (Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)).symm
        _ ≤ _ := Finset.card_le_card fun e he => by
            rcases Finset.mem_image.mp he with ⟨ab, hab, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩
    exact (by exact_mod_cast h1.trans h2 : (R_sel.card : ℝ) ≤ _).trans hcard_ω_N
  have hR_small : (R_sel.card : ℝ) * N ^ (-(2:ℝ)/5) ≤ 1 / 2 := by
    calc (R_sel.card : ℝ) * N ^ (-(2:ℝ)/5)
        ≤ (3 * N ^ ((2:ℝ)/5 - ε)) * N ^ (-(2:ℝ)/5) := mul_le_mul_of_nonneg_right hR_card (by positivity)
      _ = 3 * N ^ (-ε) := by rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ 1 / 2 := by
          have h6 : (6 : ℝ) ≤ N ^ ε := (hconst_le_A 6 (by norm_num) (by norm_num)).trans (hA_le_N ε (by dsimp only [α]; linarith))
          rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hpow2_p := hPow2_props (show 8 ≤ K ^ 2 by nlinarith [show 10000 ≤ K from hb.hK_10k]) hR_mem hR_small
  have hL_pow2_an : ∀ z : ℂ, 1 / 5 < z.re →
      AnalyticAt ℂ L_pow2 z ∧ Complex.exp (L_pow2 z) = LSeries (fun n => (hPow2 R_sel n : ℂ)) z ∧
      ‖L_pow2 z‖ ≤ 6 * N ^ ((2:ℝ)/5 - ε - 2 * z.re) := fun z hz => by
    have hterm_norm : ∀ m ∈ R_sel, ‖((m ^ 2 : ℕ) : ℂ) ^ (-z)‖ ≤ N ^ (-2 * z.re) := fun m hm => by
      have hm_ge : N ≤ (m : ℝ) := by dsimp only [N]; exact_mod_cast hR_mem m hm
      have hK2_pos : 0 < K ^ 2 := by nlinarith [hb.hK_10k]
      have hm_pos : 0 < m ^ 2 := pow_pos (lt_of_lt_of_le hK2_pos (hR_mem m hm)) 2
      rw [Complex.norm_natCast_cpow_of_pos hm_pos, Complex.neg_re]
      have hge2 : N ^ (2 : ℕ) ≤ ((m ^ 2 : ℕ) : ℝ) := by push_cast; exact pow_le_pow_left₀ hN_pos.le hm_ge 2
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hge2 (by linarith)).trans_eq ?_
      rw [← Real.rpow_natCast N 2, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hterm_half : ∀ m ∈ R_sel, ‖((m ^ 2 : ℕ) : ℂ) ^ (-z)‖ ≤ 1 / 2 := fun m hm => by
      refine (hterm_norm m hm).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith : -2 * z.re ≤ -(2:ℝ)/5)).trans ?_
      rw [show (-(2:ℝ)/5 : ℝ) = -((2:ℝ)/5) by ring, Real.rpow_neg hN_pos.le, one_div (2 : ℝ)]
      exact inv_anti₀ (by norm_num) ((hconst_le_A 2 (by norm_num) (by norm_num)).trans (hA_le_N _ (by dsimp only [α]; linarith)))
    have hslit : ∀ m ∈ R_sel, 1 - ((m ^ 2 : ℕ) : ℂ) ^ (-z) ∈ Complex.slitPlane := fun m hm => by
      left; have hs := hterm_half m hm
      have hre : (((m ^ 2 : ℕ) : ℂ) ^ (-z)).re ≤ ‖((m ^ 2 : ℕ) : ℂ) ^ (-z)‖ :=
        (le_abs_self _).trans (Complex.abs_re_le_norm _)
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have han : AnalyticAt ℂ L_pow2 z := by
      dsimp only [L_pow2, blkL_pow2]; refine AnalyticAt.neg (Finset.analyticAt_fun_sum _ fun m hm => ?_)
      have hm0 : ((m ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
        have hK2_pos : 0 < K ^ 2 := pow_pos (lt_of_lt_of_le (by norm_num) hb.hK_10k) 2
        exact (pow_pos (lt_of_lt_of_le hK2_pos (hR_mem m hm)) 2).ne')
      have hcpow : AnalyticAt ℂ (fun w : ℂ => ((m ^ 2 : ℕ) : ℂ) ^ (-w)) z := by
        have : (fun w : ℂ => ((m ^ 2 : ℕ) : ℂ) ^ (-w)) = fun w => Complex.exp (Complex.log ((m ^ 2 : ℕ) : ℂ) * (-w)) := by
          ext w; rw [Complex.cpow_def_of_ne_zero hm0]
        rw [this]; exact (analyticAt_const.mul analyticAt_id.neg).cexp
      exact (analyticAt_const.sub hcpow).clog (hslit m hm)
    have hexp : Complex.exp (L_pow2 z) = LSeries (fun n => (hPow2 R_sel n : ℂ)) z := by
      rw [(hpow2_p.2.2.2.2.2 z hz).2]; dsimp only [L_pow2, blkL_pow2]
      rw [Complex.exp_neg, Complex.exp_sum, Finset.prod_inv_distrib]
      congr 1; exact Finset.prod_congr rfl fun m hm => by rw [Complex.exp_log (Complex.slitPlane_ne_zero (hslit m hm))]
    have hbd : ‖L_pow2 z‖ ≤ 6 * N ^ ((2:ℝ)/5 - ε - 2 * z.re) := by
      dsimp only [L_pow2, blkL_pow2]; rw [norm_neg]
      calc ‖∑ m ∈ R_sel, Complex.log (1 - ((m ^ 2 : ℕ) : ℂ) ^ (-z))‖
          ≤ ∑ m ∈ R_sel, ‖Complex.log (1 - ((m ^ 2 : ℕ) : ℂ) ^ (-z))‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ R_sel, 2 * N ^ (-2 * z.re) := Finset.sum_le_sum fun m hm =>
            (norm_log_one_sub_le_two_mul (hterm_half m hm)).trans
              (mul_le_mul_of_nonneg_left (hterm_norm m hm) (by norm_num))
        _ = (R_sel.card : ℝ) * (2 * N ^ (-2 * z.re)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 * N ^ ((2:ℝ)/5 - ε)) * (2 * N ^ (-2 * z.re)) := mul_le_mul_of_nonneg_right hR_card (by positivity)
        _ = 6 * N ^ ((2:ℝ)/5 - ε - 2 * z.re) := by
            have : N ^ ((2:ℝ)/5 - ε) * N ^ (-2 * z.re) = N ^ ((2:ℝ)/5 - ε - 2 * z.re) := by
              rw [← Real.rpow_add hN_pos]; congr 1; ring
            linear_combination 6 * this
    exact ⟨han, hexp, hbd⟩
  -- Bound `L_sqf 1` and `L_pow2 1` to obtain `δ0_adj`
  have hL_sqf_real : L_sqf 1 = ((L_sqf 1).re : ℂ) := by
    have him : (L_sqf 1).im = 0 := by
      dsimp only [L_sqf, blkL_sqf]; rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hm_pos : (0 : ℝ) < (mBlk K e : ℝ) := lt_of_lt_of_le hN_pos (hbb.1 e).1
      have harg_eq : 1 + ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) =
          ((1 + (if ω e then sgnBlk K e else 0) / (mBlk K e : ℝ) : ℝ) : ℂ) := by
        rw [Complex.cpow_neg_one]; push_cast; ring
      have hpos : 0 < 1 + (if ω e then sgnBlk K e else 0) / (mBlk K e : ℝ) := by
        have h1 : |(if ω e then sgnBlk K e else 0) / (mBlk K e : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hm_pos]
          cases ω e
          · simp
          · simp [hbb.2.1 e]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hm_ge2 e)
        linarith [(abs_le.mp h1).1]
      rw [harg_eq, ← Complex.ofReal_log hpos.le, Complex.ofReal_im]
    exact Complex.ext rfl (by simp [him])
  have hL_pow2_real : L_pow2 1 = ((L_pow2 1).re : ℂ) := by
    have him : (L_pow2 1).im = 0 := by
      dsimp only [L_pow2, blkL_pow2]; rw [Complex.neg_im, Complex.im_sum, neg_eq_zero]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_ge : (8 : ℝ) ≤ (m : ℝ) := by
        have h8m : 8 ≤ m := (show 8 ≤ K ^ 2 by nlinarith [hb.hK_10k]).trans (hR_mem m hm)
        exact_mod_cast h8m
      have harg_eq : 1 - ((m ^ 2 : ℕ) : ℂ) ^ (-(1 : ℂ)) = ((1 - 1 / ((m ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
        rw [Complex.cpow_neg_one]; push_cast; ring
      have hpos : 0 < 1 - 1 / ((m ^ 2 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
        have : 1 / ((m ^ 2 : ℕ) : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      rw [harg_eq, ← Complex.ofReal_log hpos.le, Complex.ofReal_im]
    exact Complex.ext rfl (by simp [him])
  have hL_sqf_err : ∀ z : ℂ, 1 / 5 < z.re →
      ‖L_sqf z - ∑ e : BlkIdx K, ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z)‖ ≤
        6 * N ^ ((2:ℝ)/5 - ε - 2 * z.re) := fun z hz => by
    dsimp only [L_sqf, blkL_sqf]; rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ e : BlkIdx K, ‖Complex.log (1 + ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z)) -
              ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-z)‖ := norm_sum_le _ _
      _ ≤ ∑ e : BlkIdx K, 2 * (if ω e then N ^ (-2 * z.re) else 0) := by
          refine Finset.sum_le_sum fun e _ => ?_
          refine (norm_log_one_add_sub_self_le (hsqf_small_half e z hz)).trans ?_
          cases hωe : ω e
          · simp
          · rw [ite_eq_left rfl]; simp only [ite_true]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (hsqf_term_small e z hz) 2
            simp only [hωe, ite_true] at h1
            refine h1.trans ?_
            have hm_pos : (0 : ℝ) < mBlk K e := lt_of_lt_of_le hN_pos (hbb.1 e).1
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le,
              show -z.re * ((2 : ℕ) : ℝ) = -2 * z.re by push_cast; ring]
            exact Real.rpow_le_rpow_of_nonpos hN_pos (hbb.1 e).1 (by linarith)
      _ = 2 * ((Finset.univ.filter (fun e : BlkIdx K => ω e = true)).card : ℝ) * N ^ (-2 * z.re) := by
          simp_rw [← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (3 * N ^ ((2:ℝ)/5 - ε)) * N ^ (-2 * z.re) := by gcongr
      _ = 6 * N ^ ((2:ℝ)/5 - ε - 2 * z.re) := by
          have : N ^ ((2:ℝ)/5 - ε) * N ^ (-2 * z.re) = N ^ ((2:ℝ)/5 - ε - 2 * z.re) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
          linear_combination 6 * this
  have h6_small : 6 * N ^ (-(4:ℝ)/5 - ε) ≤ (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by
    rw [show N ^ (-(4:ℝ)/5 - ε) = N ^ (-(4:ℝ)/5) * N ^ (-ε) by rw [← Real.rpow_add hN_pos, sub_eq_add_neg]]
    have h60 : (60 : ℝ) ≤ N ^ ε := (hconst_le_A 60 (by norm_num) (by norm_num)).trans (hA_le_N ε (by dsimp only [α]; linarith))
    have : 6 * N ^ (-ε) ≤ 1 / 10 := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith [show 0 ≤ N ^ (-(4:ℝ)/5) by positivity]
  set δ0_adj : ℝ := (L_sqf 1).re + (L_pow2 1).re
  have hδ0_adj_bd : |δ0_adj| ≤ (1 / 2 : ℝ) * N ^ (-(4:ℝ)/5) := by
    have hE1_1 : ‖∑ e : BlkIdx K, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ≤
        (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by
      have hpr := elemSym_blk_bounds hRH hK_exp hε0 hε1 hK_eps (J := ∅) (by simp) (r := 1) le_rfl
      have heq : elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ ∅) 1 1 =
          ∑ e : BlkIdx K, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) := by
        simp only [Finset.sdiff_empty, elemSym]
        rw [Finset.powersetCard_one, Finset.sum_map]
        refine Finset.sum_congr rfl fun e _ => by simp
      rw [← heq]
      refine hpr.hs1.trans ?_
      rw [pow_one]
      have he2 : 10 * Real.exp 2 ≤ N ^ ((9:ℝ)/10 * ε) :=
        (by
          have : Real.exp 2 ≤ 9 := by
            have h := Real.exp_bound (x := 1) (by norm_num) (n := 2) (by norm_num)
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
              Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
              div_one, abs_one] at h
            push_cast at h
            have h3 : Real.exp 1 ≤ 3 := by linarith [(abs_le.mp h).2]
            calc Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h3 2
              _ = 9 := by norm_num
          linarith : 10 * Real.exp 2 ≤ 90).trans
          ((hconst_le_A 90 (by norm_num) (by norm_num)).trans (hA_le_N _ (by dsimp only [α]; linarith)))
      rw [show N ^ ((4:ℝ)/5 + (9:ℝ)/10 * ε) = N ^ ((4:ℝ)/5) * N ^ ((9:ℝ)/10 * ε) by rw [← Real.rpow_add hN_pos],
        show N ^ (-(4:ℝ)/5) = (N ^ ((4:ℝ)/5))⁻¹ by rw [show (-(4:ℝ)/5:ℝ) = -((4:ℝ)/5) by ring, Real.rpow_neg hN_pos.le]]
      rw [div_le_iff₀ (by positivity)]
      calc Real.exp 2 = (1 / 10 : ℝ) * (10 * Real.exp 2) := by ring
        _ ≤ (1 / 10 : ℝ) * N ^ ((9:ℝ)/10 * ε) := by gcongr
        _ = (1 / 10 : ℝ) * (N ^ ((4:ℝ)/5))⁻¹ * (N ^ ((4:ℝ)/5) * N ^ ((9:ℝ)/10 * ε)) := by field_simp
    have hsplit_1 : ∑ e : BlkIdx K, ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) =
        (∑ e : BlkIdx K, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))) +
        ((∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K ε) e ω : ℝ) : ℂ) := by
      push_cast; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Complex.cpow_neg_one]; push_cast
      have : (if ω e then sgnBlk K e else 0) = qBlk K ε e * sgnBlk K e + sgnBlk K e * etaE (qBlk K ε) e ω := by
        unfold etaE; cases ω e <;> simp <;> ring
      rw [this]; push_cast; ring
    have hLsqf1 : ‖L_sqf 1‖ ≤ (3 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by
      have he1 := hL_sqf_err 1 (by norm_num)
      simp only [Complex.one_re, show (2:ℝ)/5 - ε - 2 * 1 = -(8:ℝ)/5 - ε by ring] at he1
      have he1' : ‖L_sqf 1 - ∑ e : BlkIdx K, ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))‖ ≤
          (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) :=
        he1.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith : -(8:ℝ)/5 - ε ≤ -(4:ℝ)/5 - ε)) (by norm_num)).trans h6_small)
      have hrand : ‖((∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K ε) e ω : ℝ) : ℂ)‖ ≤
          (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hgood3.le
      calc ‖L_sqf 1‖
          = ‖(L_sqf 1 - ∑ e : BlkIdx K, ((if ω e then sgnBlk K e else 0 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))) +
              ((∑ e : BlkIdx K, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))) +
               ((∑ e : BlkIdx K, (sgnBlk K e / (mBlk K e : ℝ)) * etaE (qBlk K ε) e ω : ℝ) : ℂ))‖ := by
                rw [← hsplit_1, sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ _ := add_le_add he1' (norm_add_le _ _)
        _ ≤ (3 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by linarith
    have hLpow2_1 : ‖L_pow2 1‖ ≤ (1 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by
      have hp := (hL_pow2_an 1 (by norm_num)).2.2
      simp only [Complex.one_re, show (2:ℝ)/5 - ε - 2 * 1 = -(8:ℝ)/5 - ε by ring] at hp
      exact hp.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith : -(8:ℝ)/5 - ε ≤ -(4:ℝ)/5 - ε)) (by norm_num)).trans h6_small)
    calc |δ0_adj| ≤ |(L_sqf 1).re| + |(L_pow2 1).re| := abs_add_le _ _
      _ ≤ ‖L_sqf 1‖ + ‖L_pow2 1‖ := add_le_add (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _)
      _ ≤ (4 / 10 : ℝ) * N ^ (-(4:ℝ)/5) := by linarith
      _ ≤ (1 / 2 : ℝ) * N ^ (-(4:ℝ)/5) := by linarith [show 0 ≤ N ^ (-(4:ℝ)/5) by positivity]
  exact ⟨hL_sqf_an, hpow2_p, hL_pow2_an, hL_sqf_real, hL_pow2_real, hL_sqf_err, h6_small, hδ0_adj_bd, hR_card⟩

end BN02
end
