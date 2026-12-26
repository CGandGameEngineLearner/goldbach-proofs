import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlock3PA

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

private lemma norm_zeta_strip_le_lin {σ t : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 4) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 35 * (1 + |t|) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs1_lb : 1 / 4 ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    rw [show (s - 1).re = σ - 1 by simp [s], abs_of_neg (by linarith)] at this; linarith
  by_cases ht : |t| ≤ 2
  · have hns : ‖s‖ ≤ 3 := (Complex.norm_le_abs_re_add_abs_im s).trans (by
      simp [s, abs_of_pos (by linarith : 0 < σ)]; linarith)
    have hns1 : ‖s + 1‖ ≤ 4 := (norm_add_le s 1).trans (by rw [norm_one]; linarith)
    have hns2 : ‖s + 2‖ ≤ 5 := (norm_add_le s 2).trans (by rw [Complex.norm_ofNat]; linarith)
    have hq := zeta_poly_bound_quarter (show -1 ≤ s.re by simp [s]; linarith) hs1_lb
    have hprod : ‖s * (s + 1) * (s + 2)‖ ≤ 60 := by
      rw [norm_mul, norm_mul]
      calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤ 3 * 4 * 5 := by gcongr
        _ = 60 := by norm_num
    linarith [abs_nonneg t]
  · push Not at ht
    have hne1 : s ≠ 1 := fun h => by
      have := congrArg Complex.im h; simp [s] at this; rw [this, abs_zero] at ht; linarith
    have hZ := norm_Z_le (by simp [s]; linarith : 1 / 4 ≤ s.re)
    have heq : riemannZeta s = Z s / (s - 1) := by simp only [Z, hne1, ↓reduceIte]; field_simp [sub_ne_zero.mpr hne1]
    have hns : 1 + ‖s‖ ≤ (5 / 2 : ℝ) * |t| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        mul_zero, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        mul_one, zero_add] at this
      rw [abs_of_pos (by linarith : 0 < σ)] at this; linarith
    have hd : |t| ≤ ‖s - 1‖ := by simpa [s] using Complex.abs_im_le_norm (s - 1)
    rw [heq, norm_div]
    calc ‖Z s‖ / ‖s - 1‖ ≤ (5 * (1 + ‖s‖) ^ 2) / |t| :=
          div_le_div₀ (by positivity) hZ (by linarith) hd
      _ ≤ (5 * ((5 / 2 : ℝ) * |t|) ^ 2) / |t| := by gcongr
      _ = (125 / 4 : ℝ) * |t| := by field_simp [(show |t| ≠ 0 by linarith)]; ring
      _ ≤ 35 * (1 + |t|) := by linarith

set_option maxHeartbeats 1200000 in
lemma R_EJ_blk_partB (hRH : RiemannHypothesis) {K k : ℕ} {z : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ))
    (hk_big : 10 ^ 100 * ((k + 1 : ℕ) : ℝ) ^ 52 ≤ (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 3)
    {J : Finset (BlkIdx K)} (hJ : J.card ≤ D0Blk K k) {r : ℕ} (hr : 1 ≤ r)
    (hsm : ((K ^ 2 : ℕ) : ℝ) ^ r ≤ z)
    (hlg : z ^ ((1:ℝ)/100) <
      (3 * Real.exp 1 * ((k + 1 : ℕ) : ℝ) * ((K ^ 2 : ℕ) : ℝ) ^ ((1:ℝ)/50) /
        ((r : ℝ) * Real.sqrt (Real.log ((K ^ 2 : ℕ) : ℝ)))) ^ r) :
    12 * z ^ (-(99:ℝ)/100) *
      (∑ I ∈ (Finset.univ \ J).powersetCard r,
        (∏ e ∈ I, qBlk K k e) *
          ∑ j ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (4 * z ^ (-(99:ℝ)/100))⌋₊,
            boxcar4 (z ^ (-(99:ℝ)/100)) (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (j : ℝ))) ≤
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
  have hL_le_N : L ≤ N := by linarith [Real.log_le_sub_one_of_pos hb.hN_pos]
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
  set S_box : ℝ := ∑ I ∈ (Finset.univ \ J).powersetCard r,
    (∏ e ∈ I, qBlk K k e) *
      ∑ j ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (4 * Δ0)⌋₊,
        boxcar4 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (j : ℝ))
  let g_bc : ℂ → ℂ := fun s => (B1 Δ0 s) ^ 4 * riemannZeta s * (z : ℂ) ^ s
  have hbc_eq : (S_box : ℂ) =
      (B1 Δ0 1) ^ 4 * (z : ℂ) * elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r 1 +
      (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    have hint_I : ∀ I ∈ (Finset.univ \ J).powersetCard r, Integrable (fun t : ℝ =>
        ((∏ e ∈ I, qBlk K k e : ℝ) : ℂ) *
          (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
          riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := fun I _ => by
      have hIp := hprod_pos I
      have hB : Continuous (fun t : ℝ => (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4) :=
        Continuous.pow (continuous_iff_continuousAt.mpr fun t =>
          (B1_analyticAt hΔ0 _).continuousAt.comp hlin_crit.continuousAt) 4
      have hcont : Continuous (fun t : ℝ =>
          ((∏ e ∈ I, qBlk K k e : ℝ) : ℂ) *
            (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
            riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
        ((continuous_const.mul hB).mul hζ_crit).mul
          (hlin_crit.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hz_pos hIp).ne')))
      refine ((boxcar4_kernel_decay hΔ0 hΔ1 hδ0 hδ1).1.const_mul
        (|∏ e ∈ I, qBlk K k e| * 1296 * C_ζ * (z / ((I.prod (mBlk K) : ℕ) : ℝ)) ^ (1 / 2 + δ0))).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hpow4 : ‖B1 Δ0 s‖ ^ 4 ≤ 1296 / (1 + Δ0 * |t|) ^ 4 :=
        (pow_le_pow_left₀ (norm_nonneg _) (hb1_crit t) 4).trans_eq (by rw [div_pow]; norm_num)
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hz_pos hIp), show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
      calc _ ≤ |∏ e ∈ I, qBlk K k e| * (1296 / (1 + Δ0 * |t|) ^ 4) * (C_ζ * (1 + |t|) ^ δ0) *
              (z / ((I.prod (mBlk K) : ℕ) : ℝ)) ^ (1 / 2 + δ0) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left hpow4 (abs_nonneg _)) (hζ_bd t) (norm_nonneg _) (by positivity))
              (by positivity)
        _ = _ := by ring
    dsimp only [S_box]; rw [Complex.ofReal_sum]
    have hterm_eq : ∀ I ∈ (Finset.univ \ J).powersetCard r,
        (((∏ e ∈ I, qBlk K k e) *
            ∑ j ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (4 * Δ0)⌋₊,
              boxcar4 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (j : ℝ)) : ℝ) : ℂ) =
        (B1 Δ0 1) ^ 4 * (z : ℂ) * (∏ e ∈ I, ((qBlk K k e * 1 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))) +
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
          ((∏ e ∈ I, qBlk K k e : ℝ) : ℂ) *
            (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
            riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := fun I _ => by
      rw [Complex.ofReal_mul, boxcar4_mellin_eq hRH (div_pos hz_pos (hprod_pos I)) hΔ0 hΔ1 hδ0 hδ1, mul_add]
      have h1 : ((∏ e ∈ I, qBlk K k e : ℝ) : ℂ) * ((B1 Δ0 1) ^ 4 * ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ)) =
          (B1 Δ0 1) ^ 4 * (z : ℂ) * ∏ e ∈ I, ((qBlk K k e * 1 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) := by
        have hc := hcpow_split I 1; simp only [Complex.cpow_one] at hc
        rw [hc, Finset.prod_mul_distrib (f := fun e => ((qBlk K k e * 1 : ℝ) : ℂ)) (g := fun e => (mBlk K e : ℂ) ^ (-(1 : ℂ))),
          show (∏ e ∈ I, ((qBlk K k e * 1 : ℝ) : ℂ)) = ((∏ e ∈ I, qBlk K k e : ℝ) : ℂ) by rw [Complex.ofReal_prod]; simp]; ring
      rw [h1, mul_left_comm ((∏ e ∈ I, qBlk K k e : ℝ) : ℂ) (1 / (2 * Real.pi : ℂ)), ← integral_const_mul]
      congr 1; congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← (int_finset_sum_c2 _ _ hint_I).2]
    have hfac : (∫ t : ℝ, ∑ I ∈ (Finset.univ \ J).powersetCard r,
          ((∏ e ∈ I, qBlk K k e : ℝ) : ℂ) *
            (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
            riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [g_bc, elemSym]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
      rw [hcpow_split I _, Finset.prod_mul_distrib (f := fun e => ((qBlk K k e * 1 : ℝ) : ℂ))
        (g := fun e => (mBlk K e : ℂ) ^ (-(((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))),
        show (∏ e ∈ I, ((qBlk K k e * 1 : ℝ) : ℂ)) = ((∏ e ∈ I, qBlk K k e : ℝ) : ℂ) by rw [Complex.ofReal_prod]; simp]; ring
    rw [hfac]; unfold elemSym; ring
  have hSbox_nn : 0 ≤ S_box := Finset.sum_nonneg fun I _ =>
    mul_nonneg (Finset.prod_nonneg fun e _ => (hqb.hq01 e).1) (Finset.sum_nonneg fun _ _ => boxcar4_nonneg hΔ0 _)
  rw [show 12 * Δ0 * S_box = 12 * Δ0 * ‖(S_box : ℂ)‖ by rw [Complex.norm_real, Real.norm_of_nonneg hSbox_nn], hbc_eq]
  have hN_pow_L : ∀ c : ℝ, 1 ≤ c → (c : ℝ) ≤ N ^ ((1:ℝ)/4) →
      c * N ^ (-(3:ℝ)/4 * (r : ℝ)) ≤ L ^ (-(1:ℝ)/2 * (r : ℝ)) := fun c hc1 hcN => by
    have hsp : N ^ (-(3:ℝ)/4 * (r : ℝ)) = N ^ (-(1:ℝ)/4 * (r : ℝ)) * N ^ (-(1:ℝ)/2 * (r : ℝ)) := by
      rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
    have h1 : c * N ^ (-(1:ℝ)/4 * (r : ℝ)) ≤ 1 := by
      calc _ ≤ N ^ ((1:ℝ)/4) * N ^ (-(1:ℝ)/4) :=
            mul_le_mul hcN (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by nlinarith only [hr1])) (Real.rpow_nonneg hb.hN_pos.le _) (Real.rpow_nonneg hb.hN_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hb.hN_pos]; norm_num
    rw [hsp]
    calc c * (N ^ (-(1:ℝ)/4 * (r : ℝ)) * N ^ (-(1:ℝ)/2 * (r : ℝ)))
        = (c * N ^ (-(1:ℝ)/4 * (r : ℝ))) * N ^ (-(1:ℝ)/2 * (r : ℝ)) := by ring
      _ ≤ 1 * L ^ (-(1:ℝ)/2 * (r : ℝ)) :=
          mul_le_mul h1 (Real.rpow_le_rpow_of_nonpos hL_pos hL_le_N (by nlinarith only [hr1])) (Real.rpow_nonneg hb.hN_pos.le _) (by norm_num)
      _ = _ := one_mul _
  have hres_b : 12 * Δ0 * ‖(B1 Δ0 1) ^ 4 * (z : ℂ) * elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r 1‖ ≤
      (1 / 8 : ℝ) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
    have hb1_le : ‖B1 Δ0 1‖ ≤ 6 := by simpa using norm_B1_div_bound hΔ0 (σ := 1) (by simp; linarith) (t := 0)
    have hz1 : Δ0 * z = z ^ ((1:ℝ)/100) := by
      rw [show Δ0 * z = z ^ (-(99:ℝ)/100) * z ^ (1 : ℝ) by dsimp only [Δ0]; rw [Real.rpow_one],
        ← Real.rpow_add hz_pos]; norm_num
    have h3 : (3 : ℝ) ≤ N ^ ((23:ℝ)/100) := by
      have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 23/100)
      rw [← Real.exp_mul] at this; exact (by linarith [Real.add_one_le_exp (9200 : ℝ)] : (3:ℝ) ≤ Real.exp (40000 * (23/100))).trans this
    have hpow : (3 * kp / L * N ^ (-(49:ℝ)/50)) ^ r ≤ N ^ (-(3:ℝ)/4 * (r : ℝ)) := by
      refine (pow_le_pow_left₀ (by positivity) ?_ r).trans_eq (by rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hb.hN_pos.le])
      calc 3 * kp / L * N ^ (-(49:ℝ)/50) ≤ 3 * 1 * N ^ (-(49:ℝ)/50) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one hL_pos).mpr hkp_L) (by norm_num))
              (Real.rpow_nonneg hb.hN_pos.le _)
        _ ≤ N ^ ((23:ℝ)/100) * N ^ (-(49:ℝ)/50) :=
            mul_le_mul_of_nonneg_right (by linarith only [h3]) (Real.rpow_nonneg hb.hN_pos.le _)
        _ = N ^ (-(3:ℝ)/4) := by rw [← Real.rpow_add hb.hN_pos]; exact congrArg₂ (· ^ ·) rfl (by norm_num)
    have hcN : (8 * 12 * 1296 : ℝ) ≤ N ^ ((1:ℝ)/4) := by
      have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/4)
      rw [← Real.exp_mul, show (40000 : ℝ) * (1 / 4) = 10000 by norm_num] at this
      exact ((by norm_num : (8 * 12 * 1296 : ℝ) ≤ (2 : ℝ) ^ 20).trans
        ((pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1) 20).trans
          (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num)))).trans this
    have hkill := hN_pow_L (8 * 12 * 1296) (by norm_num) hcN
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
    calc 12 * Δ0 * (‖B1 Δ0 1‖ ^ 4 * z * ‖elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r 1‖)
        = 12 * (Δ0 * z) * (‖B1 Δ0 1‖ ^ 4 * ‖elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r 1‖) := by ring
      _ ≤ 12 * z ^ ((1:ℝ)/100) * (1296 * N ^ (-(3:ℝ)/4 * (r : ℝ))) := by
          rw [hz1]; exact mul_le_mul_of_nonneg_left (mul_le_mul
            (by simpa [show (6:ℝ)^4 = 1296 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) hb1_le 4)
            (hes.htriv_one.trans hpow) (norm_nonneg _) (by norm_num)) (by positivity)
      _ = (1 / 8) * z ^ ((1:ℝ)/100) * (8 * 12 * 1296 * N ^ (-(3:ℝ)/4 * (r : ℝ))) := by ring
      _ ≤ (1 / 8) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by gcongr
  set T1 : ℝ := N ^ ((1:ℝ)/4)
  set T2 : ℝ := z ^ 2
  have hT1_pos : 0 < T1 := Real.rpow_pos_of_pos hb.hN_pos _
  have hT2_ge2 : 2 ≤ T2 := by
    have hz2 : 2 ≤ z := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
    dsimp only [T2]; nlinarith only [hz2]
  obtain ⟨hbz_int, hbz_bd⟩ := boxcar4_zeta_L1_int_bound (by linarith : 1 / 2 ≤ 1 / 2 + δ0) (by linarith : 1 / 2 + δ0 ≤ 3 / 4) hΔ0 hΔ1
  obtain ⟨hbt_int, hbt_bd⟩ := boxcar4_zeta_L1_tail_int_bound (by linarith : 1 / 2 ≤ 1 / 2 + δ0) (by linarith : 1 / 2 + δ0 ≤ 3 / 4) hΔ0 hΔ1 hT2_ge2
  let f1 : ℝ → ℝ := Set.indicator (Set.Icc (-T1) T1)
    (fun _ => 1296 * (35 * (1 + T1)) * z ^ (1 / 2 + δ0) * (3 * kp / L * N ^ (-(12:ℝ)/25)) ^ r)
  let f2 : ℝ → ℝ := fun t => (1296 * z ^ (1 / 2 + δ0) * E_in) *
    (‖riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ / (1 + Δ0 * |t|) ^ 4)
  let f3 : ℝ → ℝ := fun t => (1296 * z ^ (1 / 2 + δ0)) *
    Set.indicator {u : ℝ | T2 ≤ |u|}
      (fun u => ‖riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ / (1 + Δ0 * |u|) ^ 4) t
  have hpt : ∀ t : ℝ, ‖g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      f1 t + f2 t + f3 t := fun t => by
    set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hpow4 : ‖B1 Δ0 s‖ ^ 4 ≤ 1296 / (1 + Δ0 * |t|) ^ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hb1_crit t) 4).trans_eq (by rw [div_pow]; norm_num)
    have hf1_nn : 0 ≤ f1 t := Set.indicator_nonneg (fun _ _ => by positivity) _
    have hf2_nn : 0 ≤ f2 t := by dsimp only [f2]; positivity
    have hf3_nn : 0 ≤ f3 t := mul_nonneg (by positivity)
      (Set.indicator_nonneg (fun u _ => div_nonneg (norm_nonneg _) (pow_nonneg (by linarith [mul_nonneg hΔ0.le (abs_nonneg u)]) 4)) _)
    by_cases h1 : |t| ≤ T1
    · have hle1 : ‖g_bc s * elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r s‖ ≤ f1 t := by
        dsimp only [g_bc, f1]; rw [Set.indicator_of_mem (abs_le.mp h1), norm_mul, norm_mul, norm_mul, norm_pow,
          Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
        have hB1 : ‖B1 Δ0 s‖ ^ 4 ≤ 1296 := hpow4.trans (div_le_self (by norm_num) (one_le_pow₀ (by linarith [mul_nonneg hΔ0.le (abs_nonneg t)])))
        have hζ1 : ‖riemannZeta s‖ ≤ 35 * (1 + T1) :=
          (norm_zeta_strip_le_lin (by linarith) (by linarith)).trans (by linarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hB1 hζ1 (norm_nonneg _) (by norm_num)) (Real.rpow_nonneg hz_pos.le _))
          (hes.htriv_half (fun _ => 1) s (fun _ => by simp) (by simp [s]; linarith)) (norm_nonneg _) (by positivity)
      linarith
    · push Not at h1
      by_cases h2 : |t| ≤ T2
      · have hlog_t : Real.log (2 + |t|) ≤ 24 * (r : ℝ) * L :=
          (Real.log_le_log (by linarith [abs_nonneg t]) (by linarith : 2 + |t| ≤ 2 + z ^ 2)).trans (by nlinarith only [hlog_z2, hr1, hL_ge1])
        have hle2 : ‖g_bc s * elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r s‖ ≤ f2 t := by
          dsimp only [g_bc, f2]; rw [norm_mul, norm_mul, norm_mul, norm_pow,
            Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
          calc _ = ‖B1 Δ0 s‖ ^ 4 * ‖riemannZeta s‖ * z ^ (1 / 2 + δ0) *
                  ‖elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r s‖ := by ring
            _ ≤ (1296 / (1 + Δ0 * |t|) ^ 4) * ‖riemannZeta s‖ * z ^ (1 / 2 + δ0) * E_in :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow4 (norm_nonneg _)) (by positivity))
                  (hes.hcrit_one t h1.le hlog_t) (norm_nonneg _) (by positivity)
            _ = _ := by ring
        linarith
      · push Not at h2
        have he1 : ‖elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r s‖ ≤ 1 :=
          (hes.htriv_half (fun _ => 1) s (fun _ => by simp) (by simp [s]; linarith)).trans (pow_le_one₀ (by positivity) (by
            have h3 : (3 : ℝ) ≤ N ^ ((12:ℝ)/25) := by
              have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 12/25)
              rw [← Real.exp_mul] at this; exact (by linarith [Real.add_one_le_exp (19200 : ℝ)] : (3:ℝ) ≤ Real.exp (40000 * (12/25))).trans this
            calc 3 * kp / L * N ^ (-(12:ℝ)/25) ≤ 3 * 1 * N ^ (-(12:ℝ)/25) := by
                  rw [mul_div_assoc]
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one hL_pos).mpr hkp_L) (by norm_num))
                    (Real.rpow_nonneg hb.hN_pos.le _)
              _ ≤ N ^ ((12:ℝ)/25) * N ^ (-(12:ℝ)/25) :=
                  mul_le_mul_of_nonneg_right (by linarith only [h3]) (Real.rpow_nonneg hb.hN_pos.le _)
              _ = 1 := by rw [← Real.rpow_add hb.hN_pos]; norm_num))
        have hle3 : ‖g_bc s * elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r s‖ ≤ f3 t := by
          dsimp only [g_bc, f3]; rw [Set.indicator_of_mem (show T2 ≤ |t| from h2.le),
            norm_mul, norm_mul, norm_mul, norm_pow,
            Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
          calc _ = ‖B1 Δ0 s‖ ^ 4 * ‖riemannZeta s‖ * z ^ (1 / 2 + δ0) *
                  ‖elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r s‖ := by ring
            _ ≤ (1296 / (1 + Δ0 * |t|) ^ 4) * ‖riemannZeta s‖ * z ^ (1 / 2 + δ0) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow4 (norm_nonneg _)) (by positivity))
                  he1 (norm_nonneg _) (by positivity)
            _ = _ := by ring
        linarith
  have hm_set : MeasurableSet {u : ℝ | T2 ≤ |u|} := measurableSet_le measurable_const continuous_abs.measurable
  have hi1 : Integrable f1 := (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have hi2 : Integrable f2 := hbz_int.const_mul _
  have hi3 : Integrable f3 := ((integrable_indicator_iff hm_set).mpr hbt_int).const_mul _
  have hnb : ‖∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (2 * T1) * (1296 * (35 * (1 + T1)) * z ^ (1 / 2 + δ0) * (3 * kp / L * N ^ (-(12:ℝ)/25)) ^ r) +
      (1296 * z ^ (1 / 2 + δ0) * E_in) * (2 * 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + Δ0⁻¹))) +
      (1296 * z ^ (1 / 2 + δ0)) * (2 * 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + T2)) / (Δ0 * T2) ^ 3) := by
    refine ((MeasureTheory.norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) ((hi1.add hi2).add hi3) (Filter.Eventually.of_forall hpt))).trans ?_
    rw [show (∫ a : ℝ, (f1 + f2 + f3) a) = (∫ a, f1 a) + (∫ a, f2 a) + (∫ a, f3 a) by
      change (∫ a : ℝ, (f1 + f2) a + f3 a) = _
      rw [integral_add (hi1.add hi2) hi3]; congr 1; exact integral_add hi1 hi2]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · dsimp only [f1]; rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring_nf; exact le_rfl
    · dsimp only [f2]; rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hbz_bd (by positivity)
    · dsimp only [f3]; rw [integral_const_mul, integral_indicator hm_set]; exact mul_le_mul_of_nonneg_left hbt_bd (by positivity)
  have hb1_f : 12 * Δ0 * ((1 / 6 : ℝ) * ((2 * T1) * (1296 * (35 * (1 + T1)) * z ^ (1 / 2 + δ0) * (3 * kp / L * N ^ (-(12:ℝ)/25)) ^ r))) ≤
      (1 / 8 : ℝ) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
    have hT1_1 : 1 ≤ T1 := Real.one_le_rpow hb.hN_ge1 (by norm_num)
    have hT1_sq : T1 * (1 + T1) ≤ 2 * N ^ ((1:ℝ)/2) := by
      calc T1 * (1 + T1) ≤ T1 * (2 * T1) := mul_le_mul_of_nonneg_left (by linarith) hT1_pos.le
        _ = 2 * (N ^ ((1:ℝ)/4) * N ^ ((1:ℝ)/4)) := by dsimp only [T1]; ring
        _ = 2 * N ^ ((1:ℝ)/2) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; exact congrArg₂ (· ^ ·) rfl (by norm_num)
    have hzd : Δ0 * z ^ (1 / 2 + δ0) ≤ z ^ ((1:ℝ)/100) * N ^ (-(1:ℝ)/2 + δ0) := by
      rw [show Δ0 * z ^ (1 / 2 + δ0) = z ^ ((1:ℝ)/100) * z ^ (-(1:ℝ)/2 + δ0) by
        dsimp only [Δ0]; rw [← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]; congr 1; ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb.hN_pos hz_ge_N (by linarith)) (by positivity)
    have h3 : (3 : ℝ) ≤ N ^ ((3:ℝ)/100) := by
      have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 3/100)
      rw [← Real.exp_mul] at this; exact (by linarith [Real.add_one_le_exp (1200 : ℝ)] : (3:ℝ) ≤ Real.exp (40000 * (3/100))).trans this
    have hpr : (3 * kp / L * N ^ (-(12:ℝ)/25)) ^ r ≤ N ^ (-(9:ℝ)/20 * (r : ℝ)) := by
      refine (pow_le_pow_left₀ (by positivity) ?_ r).trans_eq (by rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hb.hN_pos.le])
      calc 3 * kp / L * N ^ (-(12:ℝ)/25) ≤ 3 * 1 * N ^ (-(12:ℝ)/25) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((div_le_one hL_pos).mpr hkp_L) (by norm_num))
              (Real.rpow_nonneg hb.hN_pos.le _)
        _ ≤ N ^ ((3:ℝ)/100) * N ^ (-(12:ℝ)/25) :=
            mul_le_mul_of_nonneg_right (by linarith only [h3]) (Real.rpow_nonneg hb.hN_pos.le _)
        _ = N ^ (-(9:ℝ)/20) := by rw [← Real.rpow_add hb.hN_pos]; exact congrArg₂ (· ^ ·) rfl (by norm_num)
    have hN_c : (8 * 362880 : ℝ) * N ^ δ0 * N ^ (-(9:ℝ)/20 * (r : ℝ)) ≤ L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
      have hL_half : L ^ ((1:ℝ)/2 * (r : ℝ)) ≤ N ^ ((1:ℝ)/20 * (r : ℝ)) := by
        have h1 : L ≤ N ^ ((1:ℝ)/10) := by
          have hl := log_pow_le_rpow hb.hN_ge1 (k := 1) (by norm_num) (α := 1 / 20) (by norm_num)
          simp only [pow_one, Nat.cast_one] at hl
          have h20 : (20 : ℝ) ≤ N ^ ((1:ℝ)/20) := by
            have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/20)
            rw [← Real.exp_mul] at this; exact (by linarith [Real.add_one_le_exp (2000 : ℝ)] : (20:ℝ) ≤ Real.exp (40000 * (1/20))).trans this
          calc L ≤ 20 * N ^ ((1:ℝ)/20) := by simpa only [L, N, Nat.cast_pow, one_div, inv_inv] using hl
            _ ≤ N ^ ((1:ℝ)/20) * N ^ ((1:ℝ)/20) := mul_le_mul_of_nonneg_right h20 (Real.rpow_nonneg hb.hN_pos.le _)
            _ = N ^ ((1:ℝ)/10) := by rw [← Real.rpow_add hb.hN_pos]; exact congrArg₂ (· ^ ·) rfl (by norm_num)
        exact (Real.rpow_le_rpow hL_pos.le h1 (by positivity)).trans_eq (by rw [← Real.rpow_mul hb.hN_pos.le]; congr 1; ring)
      have hN1 : (8 * 362880 : ℝ) ≤ N ^ ((1:ℝ)/10) := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/10)
        rw [← Real.exp_mul] at this
        exact ((by norm_num : (8 * 362880 : ℝ) ≤ (2 : ℝ) ^ 25).trans
          ((pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1) 25).trans
            (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num)))).trans this
      have hmul : (8 * 362880 : ℝ) * N ^ δ0 * N ^ (-(9:ℝ)/20 * (r : ℝ)) * L ^ ((1:ℝ)/2 * (r : ℝ)) ≤ 1 := by
        calc _ ≤ N ^ ((1:ℝ)/10) * N ^ δ0 * N ^ (-(9:ℝ)/20 * (r : ℝ)) * N ^ ((1:ℝ)/20 * (r : ℝ)) := by gcongr
          _ = N ^ ((1:ℝ)/10 + δ0 - (2:ℝ)/5 * (r : ℝ)) := by
              rw [← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos]; congr 1; ring
          _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by linarith)
      have hinv := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (Real.rpow_nonneg hL_pos.le ((1:ℝ)/2 * (r : ℝ))))
      rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hL_pos _).ne', mul_one, one_mul] at hinv
      exact hinv.trans_eq (by rw [← Real.rpow_neg hL_pos.le]; congr 1; ring)
    calc _ = 181440 * (T1 * (1 + T1)) * (Δ0 * z ^ (1 / 2 + δ0)) * (3 * kp / L * N ^ (-(12:ℝ)/25)) ^ r := by ring
      _ ≤ 181440 * (2 * N ^ ((1:ℝ)/2)) * (z ^ ((1:ℝ)/100) * N ^ (-(1:ℝ)/2 + δ0)) * N ^ (-(9:ℝ)/20 * (r : ℝ)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hT1_sq (by norm_num)) hzd (by positivity) (by positivity))
            hpr (by positivity) (by positivity)
      _ = (1 / 8) * z ^ ((1:ℝ)/100) * ((8 * 362880) * (N ^ ((1:ℝ)/2) * N ^ (-(1:ℝ)/2 + δ0)) * N ^ (-(9:ℝ)/20 * (r : ℝ))) := by ring
      _ = (1 / 8) * z ^ ((1:ℝ)/100) * ((8 * 362880) * N ^ δ0 * N ^ (-(9:ℝ)/20 * (r : ℝ))) := by
          rw [← Real.rpow_add hb.hN_pos]; congr 4; ring
      _ ≤ (1 / 8) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by gcongr
  have hb2_f : 12 * Δ0 * ((1 / 6 : ℝ) * ((1296 * z ^ (1 / 2 + δ0) * E_in) *
      (2 * 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + Δ0⁻¹))))) ≤
      (1 / 8 : ℝ) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
    have hsq_bd : Real.sqrt (Real.log (2 + Δ0⁻¹)) ≤ 2 * (r : ℝ) * L := by
      rw [hΔ0_inv]
      calc _ ≤ Real.sqrt (4 * (r : ℝ) * L) := Real.sqrt_le_sqrt hlog_Δinv
        _ ≤ Real.sqrt ((2 * (r : ℝ) * L) ^ 2) := Real.sqrt_le_sqrt (by
            have h1 : 1 ≤ (r : ℝ) * L := one_le_mul_of_one_le_of_one_le hr1 hL_ge1
            nlinarith only [h1])
        _ = 2 * (r : ℝ) * L := Real.sqrt_sq (by positivity)
    have hz_sp : z ^ (1 / 2 + δ0) = z ^ ((1:ℝ)/100) * z ^ ((49:ℝ)/100 + δ0) := by
      rw [← Real.rpow_add hz_pos]; congr 1; ring
    have hL_sp : L * L ^ (-(5:ℝ)/2 * (r : ℝ)) ≤ L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
      rw [show L * L ^ (-(5:ℝ)/2 * (r : ℝ)) = L ^ (1 : ℝ) * L ^ (-(5:ℝ)/2 * (r : ℝ)) by rw [Real.rpow_one],
        ← Real.rpow_add hL_pos]
      exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith only [hr1])
    have hrr : (r : ℝ) ^ (-(2 : ℝ)) * (r : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hr_pos.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq, mul_inv, mul_assoc,
        inv_mul_cancel₀ hr_pos.ne', mul_one]
      exact inv_le_one_of_one_le₀ hr1
    calc _ = (5184 * 10 ^ 6) * (Δ0 * Δ0⁻¹) * z ^ ((1:ℝ)/100) * (z ^ ((49:ℝ)/100 + δ0) * E_in) *
            Real.sqrt (Real.log (2 + Δ0⁻¹)) := by rw [hz_sp]; ring
      _ ≤ (5184 * 10 ^ 6) * 1 * z ^ ((1:ℝ)/100) * (10 ^ (-(18 : ℤ)) * (r : ℝ) ^ (-(2 : ℝ)) * L ^ (-(5:ℝ)/2 * (r : ℝ))) *
            (2 * (r : ℝ) * L) := by
          rw [mul_inv_cancel₀ hΔ0.ne']
          exact mul_le_mul (mul_le_mul_of_nonneg_left hperron_key (by positivity)) hsq_bd (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * 5184 * 10 ^ 6 * 10 ^ (-(18 : ℤ))) * z ^ ((1:ℝ)/100) * ((r : ℝ) ^ (-(2 : ℝ)) * (r : ℝ)) *
            (L * L ^ (-(5:ℝ)/2 * (r : ℝ))) := by ring
      _ ≤ (1 / 8) * z ^ ((1:ℝ)/100) * 1 * L ^ (-(1:ℝ)/2 * (r : ℝ)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hrr (by positivity) (by positivity))
            hL_sp (by positivity) (by positivity)
      _ = _ := by ring
  have hb3_f : 12 * Δ0 * ((1 / 6 : ℝ) * ((1296 * z ^ (1 / 2 + δ0)) *
      (2 * 10 ^ 6 * Δ0⁻¹ * Real.sqrt (Real.log (2 + T2)) / (Δ0 * T2) ^ 3))) ≤
      (1 / 8 : ℝ) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
    have hz_pw : z ^ (1 / 2 + δ0) / (Δ0 * T2) ^ 3 ≤ z ^ ((1:ℝ)/100) * z ^ (-(2 : ℝ)) := by
      have hdt : (Δ0 * T2) ^ 3 = z ^ ((303:ℝ)/100) := by
        dsimp only [Δ0, T2]
        rw [show z ^ 2 = z ^ (2 : ℝ) by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_add hz_pos, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hz_pos.le]; norm_num
      rw [hdt, ← Real.rpow_sub hz_pos, ← Real.rpow_add hz_pos]
      exact Real.rpow_le_rpow_of_exponent_le hz_ge1 (by linarith)
    have hsq_bd : Real.sqrt (Real.log (2 + T2)) ≤ 3 * (r : ℝ) * Real.sqrt L := by
      calc _ ≤ Real.sqrt (7 * (r : ℝ) * L) := Real.sqrt_le_sqrt hlog_z2
        _ ≤ Real.sqrt (9 * (r : ℝ) ^ 2 * L) := Real.sqrt_le_sqrt
            (mul_le_mul_of_nonneg_right (by nlinarith only [hr1]) hL_pos.le)
        _ = 3 * (r : ℝ) * Real.sqrt L := by
            rw [show 9 * (r : ℝ) ^ 2 * L = (3 * (r : ℝ)) ^ 2 * L by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hkill : (8 * 3 * 5184 * 10 ^ 6 : ℝ) * (r : ℝ) * Real.sqrt L * z ^ (-(2 : ℝ)) ≤ L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
      have hz_N : z ^ (-(2 : ℝ)) ≤ N ^ (-(2 : ℝ) * (r : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos (pow_pos hb.hN_pos r) hsm (by norm_num)).trans_eq
          (by rw [← Real.rpow_natCast N r, ← Real.rpow_mul hb.hN_pos.le, show ((K ^ 2 : ℕ) : ℝ) = N from rfl]; ring_nf)
      have h2r : (r : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
      have hN_big : (8 * 3 * 5184 * 10 ^ 6 * 2 : ℝ) ≤ N ^ ((1:ℝ)/2) := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/2)
        rw [← Real.exp_mul] at this
        have h1 : (8 * 3 * 5184 * 10 ^ 6 * 2 : ℝ) ≤ 2 ^ 40 := by norm_num
        have h2 : (2 : ℝ) ^ 40 ≤ Real.exp 40 := by
          calc (2 : ℝ) ^ 40 ≤ (Real.exp 1) ^ 40 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 40
            _ = Real.exp 40 := by rw [← Real.exp_nat_mul]; norm_num
        exact h1.trans (h2.trans ((Real.exp_le_exp.mpr (by norm_num)).trans this))
      have hsqL : Real.sqrt L ≤ L ^ ((1:ℝ)/2 * (r : ℝ)) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith)
      have hNsp : N ^ (-(2 : ℝ) * (r : ℝ)) = N ^ (-(1:ℝ)/2 * (r : ℝ)) * N ^ (-(1:ℝ)/2 * (r : ℝ)) * N ^ (-(1:ℝ) * (r : ℝ)) := by
        rw [← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos]; congr 1; ring
      have h1 : Real.sqrt L * N ^ (-(1:ℝ)/2 * (r : ℝ)) ≤ 1 := by
        calc _ ≤ L ^ ((1:ℝ)/2 * (r : ℝ)) * L ^ (-(1:ℝ)/2 * (r : ℝ)) :=
              mul_le_mul hsqL (Real.rpow_le_rpow_of_nonpos hL_pos hL_le_N (by nlinarith only [hr1])) (by positivity) (by positivity)
          _ = 1 := by rw [← Real.rpow_add hL_pos, show (1 / 2 : ℝ) * (r : ℝ) + -1 / 2 * (r : ℝ) = 0 by ring, Real.rpow_zero]
      have h2 : (8 * 3 * 5184 * 10 ^ 6 : ℝ) * (r : ℝ) * N ^ (-(1:ℝ)/2 * (r : ℝ)) ≤ 1 := by
        have h2N : (2 : ℝ) ≤ N ^ ((1:ℝ)/2) / (8 * 3 * 5184 * 10 ^ 6) := by rw [le_div_iff₀ (by norm_num)]; linarith
        calc (8 * 3 * 5184 * 10 ^ 6 : ℝ) * (r : ℝ) * N ^ (-(1:ℝ)/2 * (r : ℝ))
            ≤ (8 * 3 * 5184 * 10 ^ 6 : ℝ) * ((N ^ ((1:ℝ)/2) / (8 * 3 * 5184 * 10 ^ 6)) ^ r * N ^ (-(1:ℝ)/2 * (r : ℝ))) := by
              rw [mul_assoc]; gcongr; exact h2r.trans (pow_le_pow_left₀ (by norm_num) h2N r)
          _ = (8 * 3 * 5184 * 10 ^ 6 : ℝ) * ((8 * 3 * 5184 * 10 ^ 6 : ℝ)⁻¹) ^ r := by
              congr 1; rw [div_pow, ← Real.rpow_natCast (N ^ _) r, ← Real.rpow_mul hb.hN_pos.le,
                show ((K ^ 2 : ℕ) : ℝ) = N from rfl,
                div_eq_mul_inv, mul_assoc, mul_comm (((8 * 3 * 5184 * 10 ^ 6 : ℝ) ^ r)⁻¹), ← mul_assoc,
                ← Real.rpow_add hb.hN_pos, show (1:ℝ)/2 * (r : ℝ) + -(1:ℝ)/2 * (r : ℝ) = 0 by ring, Real.rpow_zero, one_mul, inv_pow]
          _ ≤ (8 * 3 * 5184 * 10 ^ 6 : ℝ) * (8 * 3 * 5184 * 10 ^ 6 : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (by positivity) (by norm_num) hr).trans_eq (pow_one _)) (by norm_num)
          _ = 1 := by norm_num
      have h3 : N ^ (-(1:ℝ) * (r : ℝ)) ≤ L ^ (-(1:ℝ)/2 * (r : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos hL_pos hL_le_N (by nlinarith only [hr1])).trans
          (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by nlinarith only [hr1]))
      calc _ ≤ (8 * 3 * 5184 * 10 ^ 6 : ℝ) * (r : ℝ) * Real.sqrt L * N ^ (-(2 : ℝ) * (r : ℝ)) := by gcongr
        _ = (Real.sqrt L * N ^ (-(1:ℝ)/2 * (r : ℝ))) *
            ((8 * 3 * 5184 * 10 ^ 6 : ℝ) * (r : ℝ) * N ^ (-(1:ℝ)/2 * (r : ℝ))) * N ^ (-(1:ℝ) * (r : ℝ)) := by rw [hNsp]; ring
        _ ≤ 1 * 1 * L ^ (-(1:ℝ)/2 * (r : ℝ)) :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) h3 (by positivity) (by norm_num)
        _ = _ := by ring
    calc _ = (5184 * 10 ^ 6) * (Δ0 * Δ0⁻¹) * (z ^ (1 / 2 + δ0) / (Δ0 * T2) ^ 3) * Real.sqrt (Real.log (2 + T2)) := by ring
      _ ≤ (5184 * 10 ^ 6) * 1 * (z ^ ((1:ℝ)/100) * z ^ (-(2 : ℝ))) * (3 * (r : ℝ) * Real.sqrt L) := by
          rw [mul_inv_cancel₀ hΔ0.ne']
          exact mul_le_mul (mul_le_mul_of_nonneg_left hz_pw (by positivity)) hsq_bd (Real.sqrt_nonneg _) (by positivity)
      _ = (1 / 8) * z ^ ((1:ℝ)/100) * ((8 * 3 * 5184 * 10 ^ 6) * (r : ℝ) * Real.sqrt L * z ^ (-(2 : ℝ))) := by ring
      _ ≤ (1 / 8) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by gcongr
  have hpi : 1 / (2 * Real.pi) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  have hline_b : 12 * Δ0 * ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (3 / 8 : ℝ) * z ^ ((1:ℝ)/100) * L ^ (-(1:ℝ)/2 * (r : ℝ)) := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hpi hnb (norm_nonneg _) (by norm_num)) (by positivity : 0 ≤ 12 * Δ0)
    linarith
  have htri := norm_add_le ((B1 Δ0 1) ^ 4 * (z : ℂ) * elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r 1)
    ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
      elemSym (mBlk K) (fun _ => 1) (qBlk K k) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  linarith [mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 12 * Δ0)]

end BH04
end
