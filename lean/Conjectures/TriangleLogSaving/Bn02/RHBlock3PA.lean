import Mathlib
import Conjectures.TriangleLogSaving.Bn02.RHBlock3A
import Conjectures.TriangleLogSaving.Bn02.Perron
import Conjectures.TriangleLogSaving.Bn02.Perron2

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 1600000 in
lemma R_EJ_blk_partA (hRH : RiemannHypothesis) {K : ℕ} {ε C_ζ z : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10)
    (hCζ : 1 ≤ C_ζ)
    (hζ_bd : ∀ t : ℝ, ‖riemannZeta (((1 / 2 + ε / 20 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      C_ζ * (1 + |t|) ^ (ε / 20))
    (hK_eps : (10 : ℝ) ^ 29 / (ε / 20) ^ 6 * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 14 ≤
      ((K ^ 2 : ℕ) : ℝ) ^ (ε / 10))
    (hK_ζ : 10 ^ 7 * C_ζ / (ε / 20) ≤ ((K ^ 2 : ℕ) : ℝ) ^ (ε / 10))
    {J : Finset (BlkIdx K)} (hJ : J.card ≤ D0Blk K ε) {r : ℕ} (hr : 1 ≤ r)
    (hsm : ((K ^ 2 : ℕ) : ℝ) ^ r ≤ z)
    (hlg : z ^ ((1:ℝ)/5) < ((K ^ 2 : ℕ) : ℝ) ^ (((2:ℝ)/5 - 4 * ε / 5) * (r : ℝ)) / (r : ℝ) ^ r) :
    |(∑ I ∈ (Finset.univ \ J).powersetCard r,
        (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
          ∑ k ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (2 * z ^ (-(4:ℝ)/5))⌋₊,
            step2 (z ^ (-(4:ℝ)/5)) (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (k : ℝ))) -
      z * elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r| ≤
      (1 / 2 : ℝ) * z ^ ((1:ℝ)/5) * ((K ^ 2 : ℕ) : ℝ) ^ (-(ε / 10) * (r : ℝ)) := by
  have hb := aBox_bounds hK
  have hqb := q_bounds hRH hK hε0 hε1
  have hbb := blk_basic_bounds hK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  set δ0 : ℝ := ε / 20
  have hδ0 : 0 < δ0 := by dsimp only [δ0]; linarith
  have hδ1 : δ0 ≤ 1 / 4 := by dsimp only [δ0]; linarith
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hes := elemSym_blk_bounds hRH hK hε0 hε1 hK_eps hJ hr
  have hN_eps_big : 10 ^ 7 * C_ζ / δ0 ≤ N ^ (ε / 10) := hK_ζ
  have he3_le : Real.exp 3 ≤ N ^ (ε / 10) := by
    have h1 : Real.exp 3 ≤ 27 := by
      calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 3
        _ = 27 := by norm_num
    have h2 : (27 : ℝ) ≤ 10 ^ 7 * C_ζ / δ0 := by
      calc (27 : ℝ) ≤ 10 ^ 7 * 1 / (1 / 4) := by norm_num
        _ ≤ 10 ^ 7 * C_ζ / δ0 := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hCζ (by norm_num)) hδ0 hδ1
    exact (h1.trans h2).trans hN_eps_big
  have h3_le_N10 : (3 : ℝ) ≤ N ^ ((1:ℝ)/10) := by
    have h := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 1/10)
    rw [← Real.exp_mul] at h
    exact (by linarith [Real.add_one_le_exp (4000 : ℝ)] : (3:ℝ) ≤ Real.exp (40000 * (1/10))).trans h
  have hz_pos : 0 < z := lt_of_lt_of_le (pow_pos hb.hN_pos r) hsm
  have hz_ge_N : N ≤ z := (show N = N ^ (1 : ℕ) by simp).trans_le ((pow_le_pow_right₀ hb.hN_ge1 hr).trans hsm)
  have hz_ge1 : 1 ≤ z := hb.hN_ge1.trans hz_ge_N
  have hz_le_N2r : z ≤ N ^ (2 * r) := by
    have h1 : z ^ ((1:ℝ)/5) ≤ N ^ ((2:ℝ)/5 * (r : ℝ)) :=
      hlg.le.trans ((div_le_self (by positivity) (one_le_pow₀ hr1)).trans
        (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by nlinarith)))
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0:ℝ) ≤ 5)
    rw [← Real.rpow_mul hz_pos.le, ← Real.rpow_mul hb.hN_pos.le] at h2
    rw [show (1:ℝ)/5 * 5 = 1 by norm_num, Real.rpow_one,
      show (2:ℝ)/5 * (r : ℝ) * 5 = ((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h2
    exact h2
  have hlogz_le : Real.log z ≤ 2 * (r : ℝ) * Real.log N := by
    have := Real.log_le_log hz_pos hz_le_N2r; rwa [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at this
  set Δ0 : ℝ := z ^ (-(4:ℝ)/5)
  have hΔ0 : 0 < Δ0 := by positivity
  have hΔ1 : Δ0 ≤ 1 / 4 := by
    have h1 : (4 : ℝ) ≤ z ^ ((4:ℝ)/5) := by
      have := Real.rpow_le_rpow (Real.exp_pos _).le (hb.hN_exp.trans hz_ge_N) (by norm_num : (0:ℝ) ≤ 4/5)
      rw [← Real.exp_mul] at this
      exact (by linarith [Real.add_one_le_exp (32000 : ℝ)] : (4:ℝ) ≤ Real.exp (40000 * (4/5))).trans this
    rw [show Δ0 = (z ^ ((4:ℝ)/5))⁻¹ by dsimp only [Δ0]; rw [show -(4:ℝ)/5 = -((4:ℝ)/5) by ring, Real.rpow_neg hz_pos.le],
      one_div]
    exact inv_anti₀ (by norm_num) h1
  have hb1_crit : ∀ t : ℝ, ‖B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 6 / (1 + Δ0 * |t|) := fun t => by
    have hσ : Δ0 * |1 / 2 + δ0| ≤ 1 := by
      rw [abs_of_pos (by linarith)]
      calc Δ0 * (1 / 2 + δ0) ≤ (1 / 4 : ℝ) * (3 / 4) :=
            mul_le_mul hΔ1 (by linarith) (by linarith) (by norm_num)
        _ ≤ 1 := by norm_num
    exact norm_B1_div_bound hΔ0 hσ
  have hlin_crit : Continuous (fun t : ℝ => ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hζ_crit : Continuous (fun t : ℝ => riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    rw [continuous_iff_continuousAt]; intro t
    have hne : ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt hlin_crit.continuousAt
  have hΔ0_neg : ∀ p : ℝ, Δ0 ^ p = z ^ (-(4:ℝ)/5 * p) := fun p => by
    dsimp only [Δ0]; rw [← Real.rpow_mul hz_pos.le]
  set E_in : ℝ := (Real.exp 3 * (r : ℝ) / N ^ ((3:ℝ)/5 + (9:ℝ)/10 * ε)) ^ r
  have hperron_key : z ^ ((3:ℝ)/10 + (9:ℝ)/5 * δ0) * E_in ≤ N ^ (-(ε / 2) * (r : ℝ)) := by
    have hpow_z := Real.rpow_le_rpow (by positivity) hlg.le (by positivity : (0:ℝ) ≤ 3 / 2 + 9 * δ0)
    rw [← Real.rpow_mul hz_pos.le, show (1:ℝ)/5 * (3 / 2 + 9 * δ0) = (3:ℝ)/10 + (9:ℝ)/5 * δ0 by ring,
      Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hb.hN_pos.le] at hpow_z
    have hr_bd : (r : ℝ) ^ r / ((r : ℝ) ^ r) ^ ((3:ℝ)/2 + 9 * δ0) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by simpa using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hr1) (by linarith : (1:ℝ) ≤ 3 / 2 + 9 * δ0))
    have hN_exp_bd : (((2:ℝ)/5 - 4 * ε / 5) * (r : ℝ)) * ((3:ℝ)/2 + 9 * δ0) -
        ((3:ℝ)/5 + (9:ℝ)/10 * ε) * (r : ℝ) ≤ -ε * (r : ℝ) := by dsimp only [δ0]; nlinarith [mul_nonneg hε0.le hε0.le]
    calc z ^ ((3:ℝ)/10 + (9:ℝ)/5 * δ0) * E_in
        ≤ (N ^ ((((2:ℝ)/5 - 4 * ε / 5) * (r : ℝ)) * ((3:ℝ)/2 + 9 * δ0)) / ((r : ℝ) ^ r) ^ ((3:ℝ)/2 + 9 * δ0)) *
            ((Real.exp 3) ^ r * (r : ℝ) ^ r / N ^ (((3:ℝ)/5 + (9:ℝ)/10 * ε) * (r : ℝ))) := by
          dsimp only [E_in]; rw [div_pow, mul_pow, ← Real.rpow_natCast (N ^ _) r, ← Real.rpow_mul hb.hN_pos.le]
          exact mul_le_mul_of_nonneg_right hpow_z (by positivity)
      _ = (Real.exp 3) ^ r * ((r : ℝ) ^ r / ((r : ℝ) ^ r) ^ ((3:ℝ)/2 + 9 * δ0)) *
            N ^ ((((2:ℝ)/5 - 4 * ε / 5) * (r : ℝ)) * ((3:ℝ)/2 + 9 * δ0) - ((3:ℝ)/5 + (9:ℝ)/10 * ε) * (r : ℝ)) := by
          rw [Real.rpow_sub hb.hN_pos]; ring
      _ ≤ (N ^ (ε / 10)) ^ r * 1 * N ^ (-ε * (r : ℝ)) :=
          mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) he3_le r) hr_bd (by positivity) (by positivity))
            (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 hN_exp_bd) (by positivity) (by positivity)
      _ = N ^ (-(9:ℝ)/10 * ε * (r : ℝ)) := by
          rw [mul_one, ← Real.rpow_natCast _ r, ← Real.rpow_mul hb.hN_pos.le, ← Real.rpow_add hb.hN_pos]; congr 1; ring
      _ ≤ N ^ (-(ε / 2) * (r : ℝ)) := Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by nlinarith)
  have h10C_le : 10 ^ 7 * C_ζ / δ0 * N ^ (-(ε / 2) * (r : ℝ)) ≤ N ^ (-(ε / 10) * (r : ℝ)) := by
    have h1 : 10 ^ 7 * C_ζ / δ0 ≤ N ^ ((2:ℝ)/5 * ε * (r : ℝ)) :=
      hN_eps_big.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by nlinarith))
    calc _ ≤ N ^ ((2:ℝ)/5 * ε * (r : ℝ)) * N ^ (-(ε / 2) * (r : ℝ)) := by gcongr
      _ = N ^ (-(ε / 10) * (r : ℝ)) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
  have hζ_weak : ∀ t : ℝ, 1 ≤ |t| → ‖riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 * C_ζ * |t| ^ ((1:ℝ)/4) := fun t ht =>
    (hζ_bd t).trans (by
      calc C_ζ * (1 + |t|) ^ δ0 ≤ C_ζ * (2 * |t|) ^ ((1:ℝ)/4) := mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow (by positivity) (by linarith) hδ0.le).trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hδ1)) (by linarith)
        _ = C_ζ * 2 ^ ((1:ℝ)/4) * |t| ^ ((1:ℝ)/4) := by rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
        _ ≤ 2 * C_ζ * |t| ^ ((1:ℝ)/4) := by
            have h21 : (2 : ℝ) ^ ((1:ℝ)/4) ≤ 2 := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1:ℝ)/4 ≤ 1)
            calc C_ζ * 2 ^ ((1:ℝ)/4) * |t| ^ ((1:ℝ)/4)
                ≤ C_ζ * 2 * |t| ^ ((1:ℝ)/4) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h21 (by linarith)) (Real.rpow_nonneg (abs_nonneg t) _)
              _ = 2 * C_ζ * |t| ^ ((1:ℝ)/4) := by ring)
  have hcpow_split : ∀ (I : Finset (BlkIdx K)) (s : ℂ),
      ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ s = (z : ℂ) ^ s * ∏ e ∈ I, (mBlk K e : ℂ) ^ (-s) := fun I s => by
    have hIp : (0 : ℝ) < (I.prod (mBlk K) : ℕ) := by
      exact_mod_cast Finset.prod_pos fun e _ => by
        have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
    have hIp_eq : ∀ I' : Finset (BlkIdx K), ∏ e ∈ I', (mBlk K e : ℂ) ^ (-s) = (((I'.prod (mBlk K) : ℕ) : ℝ) : ℂ) ^ (-s) := by
      intro I'
      induction I' using Finset.induction_on with
      | empty => simp
      | @insert e T he ih =>
        rw [Finset.prod_insert he, Finset.prod_insert he, ih, Nat.cast_mul, Complex.ofReal_mul]
        have heq1 : (mBlk K e : ℂ) = ((mBlk K e : ℝ) : ℂ) := by norm_cast
        have hT : ∏ x ∈ T, mBlk K x = T.prod (mBlk K) := rfl
        rw [hT, heq1]
        exact (Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s)).symm
    rw [hIp_eq I, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hz_pos.le hIp.le, Complex.cpow_neg, div_eq_mul_inv]
  have hprod_pos : ∀ I : Finset (BlkIdx K), (0 : ℝ) < (I.prod (mBlk K) : ℕ) := fun I => by
    exact_mod_cast Finset.prod_pos fun e _ => by
      have : (1:ℝ) ≤ mBlk K e := hb.hN_ge1.trans (hbb.1 e).1; exact_mod_cast (show (0:ℝ) < mBlk K e by linarith)
  have hN_pow_10 : ∀ (n : ℕ), 1 ≤ n → N ^ (-(n : ℝ)) ≤ N ^ (-(ε / 10) * (r : ℝ)) → True := fun _ _ _ => trivial
  have hz_neg2_bd : C_ζ * z ^ (-(2 : ℝ)) ≤ (1 / 128 : ℝ) * N ^ (-(ε / 10) * (r : ℝ)) := by
    have h1 : z ^ (-(2 : ℝ)) ≤ N ^ (-(2 : ℝ) * (r : ℝ)) :=
      (Real.rpow_le_rpow_of_nonpos (pow_pos hb.hN_pos r) hsm (by norm_num)).trans_eq
        (by rw [← Real.rpow_natCast N r, ← Real.rpow_mul hb.hN_pos.le, show ((K ^ 2 : ℕ) : ℝ) = N from rfl]; ring_nf)
    have hc : 128 * C_ζ ≤ 10 ^ 7 * C_ζ / δ0 := by
      have h1d : 1 ≤ 1 / δ0 := (le_div_iff₀ hδ0).mpr (by linarith)
      calc 128 * C_ζ ≤ 10 ^ 7 * C_ζ * 1 := by linarith
        _ ≤ 10 ^ 7 * C_ζ * (1 / δ0) := mul_le_mul_of_nonneg_left h1d (by positivity)
        _ = 10 ^ 7 * C_ζ / δ0 := by ring
    have h2 : 128 * C_ζ * N ^ (-(2 : ℝ) * (r : ℝ)) ≤ 10 ^ 7 * C_ζ / δ0 * N ^ (-(ε / 2) * (r : ℝ)) :=
      mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by nlinarith)) (by positivity) (by positivity)
    have h3 : 128 * (C_ζ * z ^ (-(2 : ℝ))) ≤ N ^ (-(ε / 10) * (r : ℝ)) :=
      calc 128 * (C_ζ * z ^ (-(2 : ℝ))) = 128 * C_ζ * z ^ (-(2 : ℝ)) := by ring
        _ ≤ 128 * C_ζ * N ^ (-(2 : ℝ) * (r : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := h2.trans h10C_le
    linarith
  set S_step : ℝ := ∑ I ∈ (Finset.univ \ J).powersetCard r,
    (∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
      ∑ k ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (2 * Δ0)⌋₊,
        step2 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (k : ℝ))
  -- Part A: |S_step - z * elemSymR 1| ≤ (1/2) * z^(1/5) * N^(-(ε/10) * r)
  have hPartA : |S_step - z * elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r| ≤
      (1 / 2 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
    let g_st : ℂ → ℂ := fun s => (B1 Δ0 s) ^ 2 * riemannZeta s * (z : ℂ) ^ s / s
    have hst_eq : (S_step : ℂ) - (z : ℂ) * elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1 =
        ((B1 Δ0 1) ^ 2 - 1) * (z : ℂ) * elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1 +
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      have hint_I : ∀ I ∈ (Finset.univ \ J).powersetCard r, Integrable (fun t : ℝ =>
          ((∏ e ∈ I, (qBlk K ε e * sgnBlk K e) : ℝ) : ℂ) *
            (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
            riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := fun I _ => by
        have hIp := hprod_pos I
        have hlin : Continuous (fun t : ℝ => ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := hlin_crit
        have hB : Continuous (fun t : ℝ => (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2) := by
          refine Continuous.pow ?_ 2; rw [continuous_iff_continuousAt]; intro t
          exact ContinuousAt.comp (g := B1 Δ0) (B1_analyticAt hΔ0 _).continuousAt hlin.continuousAt
        have hζ : Continuous (fun t : ℝ => riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := hζ_crit
        have hcont : Continuous (fun t : ℝ =>
            ((∏ e ∈ I, (qBlk K ε e * sgnBlk K e) : ℝ) : ℂ) *
              (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
              riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
          ((((continuous_const.mul hB).mul hζ).mul
            (hlin.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hz_pos hIp).ne')))).div hlin
            fun t h0 => by have := congrArg Complex.re h0; simp at this; linarith)
        have hpt_I : ∀ t : ℝ, ‖((∏ e ∈ I, (qBlk K ε e * sgnBlk K e) : ℝ) : ℂ) *
            (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
            riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
            (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            (|∏ e ∈ I, (qBlk K ε e * sgnBlk K e)| * 108 * C_ζ * (z / ((I.prod (mBlk K) : ℕ) : ℝ)) ^ (1 / 2 + δ0)) *
              ((1 + |t|) ^ δ0 / ((1 + Δ0 * |t|) ^ 2 * (1 + |t|))) := fun t => by
          set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
          have hb1 := hb1_crit t
          have hpow2 : ‖B1 Δ0 s‖ ^ 2 ≤ 36 / (1 + Δ0 * |t|) ^ 2 := by
            calc ‖B1 Δ0 s‖ ^ 2 ≤ (6 / (1 + Δ0 * |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
              _ = 36 / (1 + Δ0 * |t|) ^ 2 := by rw [div_pow]; norm_num
          have hsinv : 1 / ‖s‖ ≤ 3 / (1 + |t|) := by
            have hr' : 1 / 2 ≤ ‖s‖ := by
              have h := Complex.abs_re_le_norm s
              rw [show s.re = 1 / 2 + δ0 by dsimp only [s]; simp, abs_of_pos (by linarith)] at h; linarith
            have hi : |t| ≤ ‖s‖ := by
              have h := Complex.abs_im_le_norm s
              rwa [show s.im = t by dsimp only [s]; simp] at h
            rw [div_le_div_iff₀ (by linarith : 0 < ‖s‖) (by linarith [abs_nonneg t] : 0 < 1 + |t|)]; linarith
          rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hz_pos hIp), show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
          calc _ = |∏ e ∈ I, (qBlk K ε e * sgnBlk K e)| * ‖B1 Δ0 s‖ ^ 2 * ‖riemannZeta s‖ *
                  (z / ((I.prod (mBlk K) : ℕ) : ℝ)) ^ (1 / 2 + δ0) * (1 / ‖s‖) := by ring
            _ ≤ |∏ e ∈ I, (qBlk K ε e * sgnBlk K e)| * (36 / (1 + Δ0 * |t|) ^ 2) * (C_ζ * (1 + |t|) ^ δ0) *
                  (z / ((I.prod (mBlk K) : ℕ) : ℝ)) ^ (1 / 2 + δ0) * (3 / (1 + |t|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _)) (hζ_bd t) (norm_nonneg _) (by positivity))
                  (by positivity)) hsinv (by positivity) (by positivity)
            _ = _ := by
                have hd1 : 1 + Δ0 * |t| ≠ 0 := by positivity
                have hd2 : 1 + |t| ≠ 0 := by linarith [abs_nonneg t]
                field_simp
                ring
        exact ((step2_kernel_decay hΔ0 hΔ1 hδ0 hδ1).1.const_mul _).mono'
          hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt_I)
      dsimp only [S_step]; rw [Complex.ofReal_sum]
      have hterm_eq : ∀ I ∈ (Finset.univ \ J).powersetCard r,
          (((∏ e ∈ I, (qBlk K ε e * sgnBlk K e)) *
              ∑ k ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (2 * Δ0)⌋₊,
                step2 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (k : ℝ)) : ℝ) : ℂ) =
          (B1 Δ0 1) ^ 2 * (z : ℂ) * (∏ e ∈ I, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))) +
          (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
            ((∏ e ∈ I, (qBlk K ε e * sgnBlk K e) : ℝ) : ℂ) *
              (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
              riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := fun I _ => by
        rw [Complex.ofReal_mul, step2_floor_mellin_eq hRH (div_pos hz_pos (hprod_pos I)) hΔ0 hΔ1 hδ0 hδ1, mul_add]
        have h1 : ((∏ e ∈ I, (qBlk K ε e * sgnBlk K e) : ℝ) : ℂ) * ((B1 Δ0 1) ^ 2 * ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ)) =
            (B1 Δ0 1) ^ 2 * (z : ℂ) * ∏ e ∈ I, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) := by
          have hc := hcpow_split I 1; simp only [Complex.cpow_one] at hc
          rw [hc, Finset.prod_mul_distrib (f := fun e => ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ)) (g := fun e => (mBlk K e : ℂ) ^ (-(1 : ℂ))),
            show (∏ e ∈ I, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ)) =
              ((∏ e ∈ I, (qBlk K ε e * sgnBlk K e) : ℝ) : ℂ) by rw [Complex.ofReal_prod]]; ring
        rw [h1, mul_left_comm ((∏ e ∈ I, (qBlk K ε e * sgnBlk K e) : ℝ) : ℂ) (1 / (2 * Real.pi : ℂ)),
          ← integral_const_mul]
        congr 1; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← (int_finset_sum_c2 _ _ hint_I).2]
      have hfac : (∫ t : ℝ, ∑ I ∈ (Finset.univ \ J).powersetCard r,
            ((∏ e ∈ I, (qBlk K ε e * sgnBlk K e) : ℝ) : ℂ) *
              (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 2 *
              riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          ∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [g_st, elemSym]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
        rw [hcpow_split I _, Finset.prod_mul_distrib (f := fun e => ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ))
          (g := fun e => (mBlk K e : ℂ) ^ (-(((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))),
          show (∏ e ∈ I, ((qBlk K ε e * sgnBlk K e : ℝ) : ℂ)) =
            ((∏ e ∈ I, (qBlk K ε e * sgnBlk K e) : ℝ) : ℂ) by rw [Complex.ofReal_prod]]; ring
      rw [hfac]; unfold elemSym; ring
    have hre_eq : |S_step - z * elemSymR (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r| =
        ‖(S_step : ℂ) - (z : ℂ) * elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1‖ := by
      rw [elemSym_one_eq_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hre_eq, hst_eq]
    have hres_err : ‖((B1 Δ0 1) ^ 2 - 1) * (z : ℂ) * elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1‖ ≤
        (1 / 4 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
      have hb1_sub : ‖B1 Δ0 1 - 1‖ ≤ Δ0 ^ 2 := by
        simpa only [norm_one, mul_one, one_pow] using norm_B1_sub_one_le hΔ0 (z := 1) (by simp; linarith)
      have hb1_le : ‖B1 Δ0 1‖ ≤ 6 := by simpa using norm_B1_div_bound hΔ0 (σ := 1) (by simp; linarith) (t := 0)
      have hsq : ‖(B1 Δ0 1) ^ 2 - 1‖ ≤ 7 * Δ0 ^ 2 := by
        rw [show (B1 Δ0 1) ^ 2 - 1 = (B1 Δ0 1 - 1) * (B1 Δ0 1 + 1) by ring, norm_mul, mul_comm (7 : ℝ)]
        exact mul_le_mul hb1_sub ((norm_add_le _ _).trans (by rw [norm_one]; linarith)) (norm_nonneg _) (by positivity)
      have hz_d : Δ0 ^ 2 * z = z ^ ((1:ℝ)/5) * z ^ (-(4:ℝ)/5) := by
        calc Δ0 ^ 2 * z = z ^ (-(4:ℝ)/5 * ((2 : ℕ) : ℝ)) * z ^ (1:ℝ) := by
              rw [← Real.rpow_natCast Δ0 2, hΔ0_neg, Real.rpow_one]
          _ = z ^ ((1:ℝ)/5) * z ^ (-(4:ℝ)/5) := by
              rw [← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]; congr 1; norm_num
      have he_le1 : ‖elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1‖ ≤ 1 :=
        hes.hs1.trans (pow_le_one₀ (by positivity) ((div_le_one (Real.rpow_pos_of_pos hb.hN_pos _)).mpr
          ((Real.exp_le_exp.mpr (by norm_num : (2:ℝ) ≤ 3)).trans
            (he3_le.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith))))))
      have hz45 : z ^ (-(4:ℝ)/5) ≤ N ^ (-(4:ℝ)/5 * (r : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos (pow_pos hb.hN_pos r) hsm (by norm_num)).trans_eq
          (by rw [← Real.rpow_natCast N r, ← Real.rpow_mul hb.hN_pos.le, show ((K ^ 2 : ℕ) : ℝ) = N from rfl]; ring_nf)
      have hN7 : (28 : ℝ) ≤ N ^ ((7:ℝ)/10) := by
        have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 7/10)
        rw [← Real.exp_mul] at this
        exact (by linarith [Real.add_one_le_exp (28000 : ℝ)] : (28:ℝ) ≤ Real.exp (40000 * (7/10))).trans this
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
      calc _ ≤ (7 * Δ0 ^ 2) * z * 1 := by gcongr
        _ = 7 * z ^ ((1:ℝ)/5) * z ^ (-(4:ℝ)/5) := by linear_combination 7 * hz_d
        _ ≤ 7 * z ^ ((1:ℝ)/5) * N ^ (-(4:ℝ)/5 * (r : ℝ)) := by gcongr
        _ ≤ 7 * z ^ ((1:ℝ)/5) * (N ^ (-(7:ℝ)/10) * N ^ (-(ε / 10) * (r : ℝ))) := by
            have hexp : -(4:ℝ)/5 * (r : ℝ) ≤ -(7:ℝ)/10 + -(ε / 10) * (r : ℝ) := by
              have : (1:ℝ) ≤ (r : ℝ) := hr1; linarith [mul_le_mul_of_nonneg_right (show -(4:ℝ)/5 + ε / 10 ≤ -(7:ℝ)/10 by linarith) (show 0 ≤ (r : ℝ) by linarith)]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_add hb.hN_pos]
            exact Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 hexp
        _ ≤ 7 * z ^ ((1:ℝ)/5) * ((28 : ℝ)⁻¹ * N ^ (-(ε / 10) * (r : ℝ))) := by
            gcongr; rw [show -(7:ℝ)/10 = -((7:ℝ)/10) by ring, Real.rpow_neg hb.hN_pos.le]; exact inv_anti₀ (by norm_num) hN7
        _ = (1 / 4) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by ring
    set T_cut : ℝ := z ^ 10
    have hT_pos : 0 < T_cut := by positivity
    have hker := step2_kernel_decay hΔ0 hΔ1 hδ0 hδ1
    obtain ⟨htail_int, htail_eq⟩ := integral_indicator_tail_rpow hT_pos (by norm_num : -(11:ℝ)/4 < -1)
    let d_in : ℝ → ℝ := fun t => (108 * C_ζ * z ^ (1 / 2 + δ0) * E_in) * ((1 + |t|) ^ δ0 / ((1 + Δ0 * |t|) ^ 2 * (1 + |t|)))
    let d_out : ℝ → ℝ := fun t => (72 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ))) *
      Set.indicator {u : ℝ | T_cut < |u|} (fun u => |u| ^ (-(11:ℝ)/4)) t
    have hpt : ∀ t : ℝ, ‖g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        d_in t + d_out t := fun t => by
      set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hb1 := hb1_crit t
      by_cases ht : |t| ≤ T_cut
      · have hlog_t : Real.log (2 + |t|) ≤ 24 * (r : ℝ) * Real.log N := by
          have h1 : 2 + |t| ≤ z ^ 11 := by
            have hz2 : 2 ≤ z := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
            have hzl : z ≤ z ^ 10 := by simpa using pow_le_pow_right₀ hz_ge1 (by norm_num : 1 ≤ 10)
            calc 2 + |t| ≤ z ^ 10 + z ^ 10 := by linarith
              _ = 2 * z ^ 10 := by ring
              _ ≤ z * z ^ 10 := by gcongr
              _ = z ^ 11 := by ring
          have hrlog : 0 ≤ (r : ℝ) * Real.log N := mul_nonneg hr_pos.le (Real.log_nonneg hb.hN_ge1)
          calc _ ≤ Real.log (z ^ 11) := Real.log_le_log (by positivity) h1
            _ = 11 * Real.log z := by rw [Real.log_pow]; norm_num
            _ ≤ 24 * (r : ℝ) * Real.log N := by linarith
        have hpow2 : ‖B1 Δ0 s‖ ^ 2 ≤ 36 / (1 + Δ0 * |t|) ^ 2 := by
          calc _ ≤ (6 / (1 + Δ0 * |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
            _ = 36 / (1 + Δ0 * |t|) ^ 2 := by rw [div_pow]; norm_num
        have hsinv : 1 / ‖s‖ ≤ 3 / (1 + |t|) := by
          have hr' : 1 / 2 ≤ ‖s‖ := by
            have h := Complex.abs_re_le_norm s
            rw [show s.re = 1 / 2 + δ0 by dsimp only [s]; simp, abs_of_pos (by linarith)] at h; linarith
          have hi : |t| ≤ ‖s‖ := by
            have h := Complex.abs_im_le_norm s
            rwa [show s.im = t by dsimp only [s]; simp] at h
          rw [div_le_div_iff₀ (by linarith : 0 < ‖s‖) (by linarith [abs_nonneg t] : 0 < 1 + |t|)]; linarith
        have hle_in : ‖g_st s * elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r s‖ ≤ d_in t := by
          dsimp only [g_st, d_in]; rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow,
            Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
          have h12 : ‖B1 Δ0 s‖ ^ 2 * ‖riemannZeta s‖ ≤ (36 / (1 + Δ0 * |t|) ^ 2) * (C_ζ * (1 + |t|) ^ δ0) :=
            mul_le_mul hpow2 (hζ_bd t) (norm_nonneg _) (by positivity)
          have h34 : z ^ (1 / 2 + δ0) * (1 / ‖s‖) ≤ z ^ (1 / 2 + δ0) * (3 / (1 + |t|)) :=
            mul_le_mul_of_nonneg_left hsinv (by positivity)
          calc _ = (‖B1 Δ0 s‖ ^ 2 * ‖riemannZeta s‖) * (z ^ (1 / 2 + δ0) * (1 / ‖s‖)) *
                  ‖elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r s‖ := by ring
            _ ≤ ((36 / (1 + Δ0 * |t|) ^ 2) * (C_ζ * (1 + |t|) ^ δ0)) * (z ^ (1 / 2 + δ0) * (3 / (1 + |t|))) * E_in :=
                mul_le_mul (mul_le_mul h12 h34 (by positivity) (by positivity))
                  (hes.hcrit_sgn t hlog_t) (norm_nonneg _) (by positivity)
            _ = _ := by
                have hd1 : 1 + Δ0 * |t| ≠ 0 := by positivity
                have hd2 : 1 + |t| ≠ 0 := by linarith [abs_nonneg t]
                field_simp
                ring
        have : 0 ≤ d_out t := by dsimp only [d_out]; exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
        linarith
      · push Not at ht
        have ht_ge1 : 1 ≤ |t| := by linarith [one_le_pow₀ hz_ge1 (n := 10)]
        have hpow2 : ‖B1 Δ0 s‖ ^ 2 ≤ 36 / (Δ0 ^ 2 * |t| ^ 2) := by
          calc _ ≤ (6 / (1 + Δ0 * |t|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
            _ ≤ (6 / (Δ0 * |t|)) ^ 2 := pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) 2
            _ = 36 / (Δ0 ^ 2 * |t| ^ 2) := by rw [div_pow, mul_pow]; norm_num
        have hsinv : 1 / ‖s‖ ≤ 1 / |t| := one_div_le_one_div_of_le (by linarith) (by simpa [s] using Complex.abs_im_le_norm s)
        have he1 : ‖elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r s‖ ≤ 1 :=
          (hes.htriv_half (sgnBlk K) s hbb.2.1 (by simp [s]; linarith)).trans (pow_le_one₀ (by positivity) (by
            calc 3 * N ^ (-(1:ℝ)/10 - ε) ≤ N ^ ((1:ℝ)/10) * N ^ (-(1:ℝ)/10 - ε) := by gcongr
              _ = N ^ (-ε) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
              _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by linarith)))
        have hle_out : ‖g_st s * elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r s‖ ≤ d_out t := by
          dsimp only [g_st, d_out]; rw [Set.indicator_of_mem (show T_cut < |t| from ht),
            norm_mul, norm_div, norm_mul, norm_mul, norm_pow,
            Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
          have h12 : ‖B1 Δ0 s‖ ^ 2 * ‖riemannZeta s‖ ≤ (36 / (Δ0 ^ 2 * |t| ^ 2)) * (2 * C_ζ * |t| ^ ((1:ℝ)/4)) :=
            mul_le_mul hpow2 (hζ_weak t ht_ge1) (norm_nonneg _) (by positivity)
          have h34 : z ^ (1 / 2 + δ0) * (1 / ‖s‖) ≤ z ^ (1 / 2 + δ0) * (1 / |t|) :=
            mul_le_mul_of_nonneg_left hsinv (by positivity)
          calc _ = (‖B1 Δ0 s‖ ^ 2 * ‖riemannZeta s‖) * (z ^ (1 / 2 + δ0) * (1 / ‖s‖)) *
                  ‖elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r s‖ := by ring
            _ ≤ ((36 / (Δ0 ^ 2 * |t| ^ 2)) * (2 * C_ζ * |t| ^ ((1:ℝ)/4))) * (z ^ (1 / 2 + δ0) * (1 / |t|)) * 1 :=
                mul_le_mul (mul_le_mul h12 h34 (by positivity) (by positivity)) he1 (norm_nonneg _) (by positivity)
            _ = (72 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ))) * |t| ^ (-(11:ℝ)/4) := by
                rw [Real.rpow_neg hΔ0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
                have : |t| ^ ((1:ℝ)/4) / (|t| ^ 2 * |t|) = |t| ^ (-(11:ℝ)/4) := by
                  rw [show |t| ^ 2 * |t| = |t| ^ (3:ℝ) by rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring,
                    ← Real.rpow_sub (by linarith : 0 < |t|)]; norm_num
                linear_combination (72 * C_ζ * z ^ (1 / 2 + δ0) / Δ0 ^ 2) * this
        have : 0 ≤ d_in t := by dsimp only [d_in]; positivity
        linarith
    have hint_norm : ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (1 / 4 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
      have hi1 := hker.1.const_mul (108 * C_ζ * z ^ (1 / 2 + δ0) * E_in)
      have hi2 := htail_int.const_mul (72 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ)))
      have hnb0 : ‖∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ∫ t : ℝ, d_in t + d_out t :=
        (MeasureTheory.norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hi1.add hi2) (Filter.Eventually.of_forall hpt))
      have hdin_eq : ∫ t : ℝ, d_in t = (108 * C_ζ * z ^ (1 / 2 + δ0) * E_in) * ∫ t : ℝ, (1 + |t|) ^ δ0 / ((1 + Δ0 * |t|) ^ 2 * (1 + |t|)) :=
        integral_const_mul _ _
      have hdout_eq : ∫ t : ℝ, d_out t = (72 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ))) * (2 * (-(T_cut ^ (-(11:ℝ)/4 + 1)) / (-(11:ℝ)/4 + 1))) := by
        have h := integral_const_mul (μ := volume) (72 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ)))
          (Set.indicator {u : ℝ | T_cut < |u|} (fun u => |u| ^ (-(11:ℝ)/4)))
        rw [htail_eq] at h; exact h
      have hnb : ‖∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (108 * C_ζ * z ^ (1 / 2 + δ0) * E_in) * (∫ t : ℝ, (1 + |t|) ^ δ0 / ((1 + Δ0 * |t|) ^ 2 * (1 + |t|))) +
          (72 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ))) * (2 * (-(T_cut ^ (-(11:ℝ)/4 + 1)) / (-(11:ℝ)/4 + 1))) := by
        rw [← hdin_eq, ← hdout_eq, ← integral_add hi1 hi2]; exact hnb0
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hpi : 1 / (2 * Real.pi) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
      have hb_in : (1 / 6 : ℝ) * ((108 * C_ζ * z ^ (1 / 2 + δ0) * E_in) * ((8 / δ0) * Δ0 ^ (-δ0))) ≤
          (1 / 8 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
        have hz_eq : z ^ (1 / 2 + δ0) * Δ0 ^ (-δ0) = z ^ ((1:ℝ)/5) * z ^ ((3:ℝ)/10 + (9:ℝ)/5 * δ0) := by
          rw [hΔ0_neg, ← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]; congr 1; ring
        have hnn : 0 ≤ C_ζ / δ0 * N ^ (-(ε / 2) * (r : ℝ)) * z ^ ((1:ℝ)/5) := by positivity
        calc _ = (144 * C_ζ / δ0) * z ^ ((1:ℝ)/5) * (z ^ ((3:ℝ)/10 + (9:ℝ)/5 * δ0) * E_in) := by
                linear_combination (144 * C_ζ / δ0) * E_in * hz_eq
          _ ≤ (144 * C_ζ / δ0) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 2) * (r : ℝ)) :=
                mul_le_mul_of_nonneg_left hperron_key (by positivity)
          _ = 144 * (C_ζ / δ0 * N ^ (-(ε / 2) * (r : ℝ)) * z ^ ((1:ℝ)/5)) := by ring
          _ ≤ (1 / 8 * 10 ^ 7) * (C_ζ / δ0 * N ^ (-(ε / 2) * (r : ℝ)) * z ^ ((1:ℝ)/5)) :=
                mul_le_mul_of_nonneg_right (by norm_num) hnn
          _ = (1 / 8) * z ^ ((1:ℝ)/5) * (10 ^ 7 * C_ζ / δ0 * N ^ (-(ε / 2) * (r : ℝ))) := by ring
          _ ≤ (1 / 8) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) :=
                mul_le_mul_of_nonneg_left h10C_le (by positivity)
      have hb_out : (1 / 6 : ℝ) * ((72 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ))) * (2 * (-(T_cut ^ (-(11:ℝ)/4 + 1)) / (-(11:ℝ)/4 + 1)))) ≤
          (1 / 8 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
        have hpw : z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ)) * T_cut ^ (-(7:ℝ)/4) ≤ z ^ ((1:ℝ)/5) * z ^ (-(2:ℝ)) := by
          rw [hΔ0_neg, show T_cut = z ^ (10:ℝ) by dsimp only [T_cut]; rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, Real.rpow_natCast],
            ← Real.rpow_mul hz_pos.le, ← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]
          exact Real.rpow_le_rpow_of_exponent_le hz_ge1 (by linarith)
        rw [show -(11:ℝ)/4 + 1 = -(7:ℝ)/4 by norm_num]
        calc _ = (96 / 7 : ℝ) * C_ζ * (z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ)) * T_cut ^ (-(7:ℝ)/4)) := by ring
          _ ≤ 16 * C_ζ * (z ^ ((1:ℝ)/5) * z ^ (-(2:ℝ))) := by
              calc (96 / 7 : ℝ) * C_ζ * (z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ)) * T_cut ^ (-(7:ℝ)/4))
                  ≤ 16 * C_ζ * (z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ)) * T_cut ^ (-(7:ℝ)/4)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) (by positivity)
                _ ≤ 16 * C_ζ * (z ^ ((1:ℝ)/5) * z ^ (-(2:ℝ))) := mul_le_mul_of_nonneg_left hpw (by linarith)
          _ = 16 * z ^ ((1:ℝ)/5) * (C_ζ * z ^ (-(2:ℝ))) := by ring
          _ ≤ 16 * z ^ ((1:ℝ)/5) * ((1 / 128 : ℝ) * N ^ (-(ε / 10) * (r : ℝ))) := mul_le_mul_of_nonneg_left hz_neg2_bd (by positivity)
          _ = (1 / 8) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by ring
      have hmid : ‖∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (108 * C_ζ * z ^ (1 / 2 + δ0) * E_in) * ((8 / δ0) * Δ0 ^ (-δ0)) +
          (72 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ))) * (2 * (-(T_cut ^ (-(11:ℝ)/4 + 1)) / (-(11:ℝ)/4 + 1))) :=
        hnb.trans (add_le_add (mul_le_mul_of_nonneg_left hker.2 (by positivity)) le_rfl)
      calc _ ≤ (1 / 6) * _ := mul_le_mul hpi hmid (norm_nonneg _) (by norm_num)
        _ = (1 / 6) * ((108 * C_ζ * z ^ (1 / 2 + δ0) * E_in) * ((8 / δ0) * Δ0 ^ (-δ0))) +
            (1 / 6) * ((72 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(2:ℝ))) * (2 * (-(T_cut ^ (-(11:ℝ)/4 + 1)) / (-(11:ℝ)/4 + 1)))) := by ring
        _ ≤ _ := by linarith
    linarith [norm_add_le (((B1 Δ0 1) ^ 2 - 1) * (z : ℂ) * elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r 1)
      ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_st (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (sgnBlk K) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))]
  exact hPartA

end BN02
end
