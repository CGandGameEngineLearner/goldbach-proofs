import Mathlib
import Conjectures.TriangleLogSaving.Bn02.RHBlock3A
import Conjectures.TriangleLogSaving.Bn02.Perron
import Conjectures.TriangleLogSaving.Bn02.Perron2

noncomputable section
namespace BN02
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 1600000 in
lemma R_EJ_blk_partB (hRH : RiemannHypothesis) {K : ℕ} {ε C_ζ z : ℝ}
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
    12 * z ^ (-(4:ℝ)/5) *
      (∑ I ∈ (Finset.univ \ J).powersetCard r,
        (∏ e ∈ I, qBlk K ε e) *
          ∑ k ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (4 * z ^ (-(4:ℝ)/5))⌋₊,
            boxcar4 (z ^ (-(4:ℝ)/5)) (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (k : ℝ))) ≤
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
  set S_box : ℝ := ∑ I ∈ (Finset.univ \ J).powersetCard r,
    (∏ e ∈ I, qBlk K ε e) *
      ∑ k ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (4 * Δ0)⌋₊,
        boxcar4 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (k : ℝ))
  -- Part B: 12 * Δ0 * S_box ≤ (1/2) * z^(1/5) * N^(-(ε/10) * r)
  have hPartB : 12 * Δ0 * S_box ≤ (1 / 2 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
    let g_bc : ℂ → ℂ := fun s => (B1 Δ0 s) ^ 4 * riemannZeta s * (z : ℂ) ^ s
    have hbc_eq : (S_box : ℂ) =
        (B1 Δ0 1) ^ 4 * (z : ℂ) * elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r 1 +
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      have hint_I : ∀ I ∈ (Finset.univ \ J).powersetCard r, Integrable (fun t : ℝ =>
          ((∏ e ∈ I, qBlk K ε e : ℝ) : ℂ) *
            (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
            riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := fun I _ => by
        have hIp := hprod_pos I
        have hlin : Continuous (fun t : ℝ => ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := hlin_crit
        have hB : Continuous (fun t : ℝ => (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4) := by
          refine Continuous.pow ?_ 4; rw [continuous_iff_continuousAt]; intro t
          exact ContinuousAt.comp (g := B1 Δ0) (B1_analyticAt hΔ0 _).continuousAt hlin.continuousAt
        have hζ : Continuous (fun t : ℝ => riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := hζ_crit
        have hcont : Continuous (fun t : ℝ =>
            ((∏ e ∈ I, qBlk K ε e : ℝ) : ℂ) *
              (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
              riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
          ((continuous_const.mul hB).mul hζ).mul
            (hlin.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (div_pos hz_pos hIp).ne')))
        have hpt_I : ∀ t : ℝ,
            ‖((∏ e ∈ I, qBlk K ε e : ℝ) : ℂ) *
              (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
              riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            (|∏ e ∈ I, qBlk K ε e| * 1296 * C_ζ * (z / ((I.prod (mBlk K) : ℕ) : ℝ)) ^ (1 / 2 + δ0)) *
              ((1 + |t|) ^ δ0 / (1 + Δ0 * |t|) ^ 4) := fun t => by
          set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
          have hb1 := hb1_crit t
          have hpow4 : ‖B1 Δ0 s‖ ^ 4 ≤ 1296 / (1 + Δ0 * |t|) ^ 4 := by
            calc _ ≤ (6 / (1 + Δ0 * |t|)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
              _ = 1296 / (1 + Δ0 * |t|) ^ 4 := by rw [div_pow]; norm_num
          rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hz_pos hIp), show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
          calc _ ≤ |∏ e ∈ I, qBlk K ε e| * (1296 / (1 + Δ0 * |t|) ^ 4) * (C_ζ * (1 + |t|) ^ δ0) *
                  (z / ((I.prod (mBlk K) : ℕ) : ℝ)) ^ (1 / 2 + δ0) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_left hpow4 (abs_nonneg _)) (hζ_bd t) (norm_nonneg _) (by positivity))
                  (by positivity)
            _ = _ := by ring
        exact ((boxcar4_kernel_decay hΔ0 hΔ1 hδ0 hδ1).1.const_mul _).mono'
          hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpt_I)
      dsimp only [S_box]; rw [Complex.ofReal_sum]
      have hterm_eq : ∀ I ∈ (Finset.univ \ J).powersetCard r,
          (((∏ e ∈ I, qBlk K ε e) *
              ∑ k ∈ Finset.Icc 1 ⌊(z / ((I.prod (mBlk K) : ℕ) : ℝ)) * Real.exp (4 * Δ0)⌋₊,
                boxcar4 Δ0 (Real.log (z / ((I.prod (mBlk K) : ℕ) : ℝ)) - Real.log (k : ℝ)) : ℝ) : ℂ) =
          (B1 Δ0 1) ^ 4 * (z : ℂ) * (∏ e ∈ I, ((qBlk K ε e * 1 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ))) +
          (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ,
            ((∏ e ∈ I, qBlk K ε e : ℝ) : ℂ) *
              (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
              riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := fun I _ => by
        rw [Complex.ofReal_mul, boxcar4_mellin_eq hRH (div_pos hz_pos (hprod_pos I)) hΔ0 hΔ1 hδ0 hδ1, mul_add]
        have h1 : ((∏ e ∈ I, qBlk K ε e : ℝ) : ℂ) * ((B1 Δ0 1) ^ 4 * ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ)) =
            (B1 Δ0 1) ^ 4 * (z : ℂ) * ∏ e ∈ I, ((qBlk K ε e * 1 : ℝ) : ℂ) * (mBlk K e : ℂ) ^ (-(1 : ℂ)) := by
          have hc := hcpow_split I 1; simp only [Complex.cpow_one] at hc
          rw [hc, Finset.prod_mul_distrib (f := fun e => ((qBlk K ε e * 1 : ℝ) : ℂ)) (g := fun e => (mBlk K e : ℂ) ^ (-(1 : ℂ))),
            show (∏ e ∈ I, ((qBlk K ε e * 1 : ℝ) : ℂ)) =
              ((∏ e ∈ I, qBlk K ε e : ℝ) : ℂ) by rw [Complex.ofReal_prod]; simp]; ring
        rw [h1, mul_left_comm ((∏ e ∈ I, qBlk K ε e : ℝ) : ℂ) (1 / (2 * Real.pi : ℂ)),
          ← integral_const_mul]
        congr 1; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← (int_finset_sum_c2 _ _ hint_I).2]
      have hfac : (∫ t : ℝ, ∑ I ∈ (Finset.univ \ J).powersetCard r,
            ((∏ e ∈ I, qBlk K ε e : ℝ) : ℂ) *
              (B1 Δ0 (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) ^ 4 *
              riemannZeta (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              ((z / ((I.prod (mBlk K) : ℕ) : ℝ) : ℝ) : ℂ) ^ (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          ∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [g_bc, elemSym]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => ?_
        rw [hcpow_split I _, Finset.prod_mul_distrib (f := fun e => ((qBlk K ε e * 1 : ℝ) : ℂ))
          (g := fun e => (mBlk K e : ℂ) ^ (-(((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))),
          show (∏ e ∈ I, ((qBlk K ε e * 1 : ℝ) : ℂ)) =
            ((∏ e ∈ I, qBlk K ε e : ℝ) : ℂ) by rw [Complex.ofReal_prod]; simp]; ring
      rw [hfac]; unfold elemSym; ring
    have hSbox_nn : 0 ≤ S_box := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Finset.prod_nonneg fun e _ => (hqb.hq01 e).1) (Finset.sum_nonneg fun k _ => boxcar4_nonneg hΔ0 _)
    have hnorm_eq : 12 * Δ0 * S_box = 12 * Δ0 * ‖(S_box : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hSbox_nn]
    rw [hnorm_eq, hbc_eq]
    have hres_b : 12 * Δ0 * ‖(B1 Δ0 1) ^ 4 * (z : ℂ) * elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r 1‖ ≤
        (1 / 8 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
      have hb1_le : ‖B1 Δ0 1‖ ≤ 6 := by simpa using norm_B1_div_bound hΔ0 (σ := 1) (by simp; linarith) (t := 0)
      have hz15 : Δ0 * z = z ^ ((1:ℝ)/5) := by
        calc Δ0 * z = z ^ (-(4:ℝ)/5) * z ^ (1:ℝ) := by rw [Real.rpow_one]
          _ = z ^ ((1:ℝ)/5) := by rw [← Real.rpow_add hz_pos]; congr 1; norm_num
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
      calc 12 * Δ0 * (‖B1 Δ0 1‖ ^ 4 * z * ‖elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r 1‖)
          = 12 * (Δ0 * z) * (‖B1 Δ0 1‖ ^ 4 * ‖elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r 1‖) := by ring
        _ ≤ 12 * (Δ0 * z) * (1296 * (3 * N ^ (-(3:ℝ)/5 - ε)) ^ r) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (by simpa [show (6:ℝ)^4 = 1296 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) hb1_le 4)
                hes.htriv_one (norm_nonneg _) (by norm_num))
              (by positivity)
        _ = (12 * 1296) * z ^ ((1:ℝ)/5) * (3 * N ^ (-(3:ℝ)/5 - ε)) ^ r := by rw [hz15]; ring
        _ ≤ 16000 * z ^ ((1:ℝ)/5) * (N ^ (-(1:ℝ)/2)) ^ r :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hz_pos.le _))
              (pow_le_pow_left₀ (by positivity) (by
                calc 3 * N ^ (-(3:ℝ)/5 - ε) ≤ N ^ ((1:ℝ)/10) * N ^ (-(3:ℝ)/5 - ε) :=
                      mul_le_mul_of_nonneg_right h3_le_N10 (Real.rpow_nonneg hb.hN_pos.le _)
                  _ = N ^ (-(1:ℝ)/2 - ε) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
                  _ ≤ N ^ (-(1:ℝ)/2) := Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith)) r)
              (by positivity) (by positivity)
        _ = 16000 * z ^ ((1:ℝ)/5) * N ^ (-(1:ℝ)/2 * (r : ℝ)) := by rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hb.hN_pos.le]
        _ ≤ (1 / 8) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
            have h1 : 16000 * N ^ (-(2:ℝ)/5 * (r : ℝ)) ≤ 1 / 8 := by
              have hN25 : (128000 : ℝ) ≤ N ^ ((2:ℝ)/5) := by
                have hpow := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 2/5)
                rw [← Real.exp_mul] at hpow
                have hexp17 : (128000 : ℝ) ≤ Real.exp (40000 * (2 / 5)) :=
                  calc (128000 : ℝ) ≤ 2 ^ 17 := by norm_num
                    _ ≤ (Real.exp 1) ^ 17 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 17
                    _ = Real.exp 17 := by rw [← Real.exp_nat_mul]; norm_num
                    _ ≤ Real.exp (40000 * (2 / 5)) := Real.exp_le_exp.mpr (by norm_num)
                exact hexp17.trans hpow
              calc 16000 * N ^ (-(2:ℝ)/5 * (r : ℝ))
                  ≤ 16000 * N ^ (-(2:ℝ)/5) :=
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith [mul_le_mul_of_nonneg_left hr1 (by norm_num : (0:ℝ) ≤ 2/5)])) (by norm_num)
                _ ≤ 16000 * (128000 : ℝ)⁻¹ := by
                    rw [show -(2:ℝ)/5 = -((2:ℝ)/5) by ring, Real.rpow_neg hb.hN_pos.le]
                    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hN25) (by norm_num)
                _ = 1 / 8 := by norm_num
            have h2 : N ^ (-(1:ℝ)/2 * (r : ℝ)) ≤ N ^ (-(2:ℝ)/5 * (r : ℝ)) * N ^ (-(ε / 10) * (r : ℝ)) := by
              rw [← Real.rpow_add hb.hN_pos]
              exact Real.rpow_le_rpow_of_exponent_le hb.hN_ge1
                (by linarith [mul_le_mul_of_nonneg_right (show -(1:ℝ)/2 ≤ -(2:ℝ)/5 - ε / 10 by linarith) hr_pos.le])
            calc 16000 * z ^ ((1:ℝ)/5) * N ^ (-(1:ℝ)/2 * (r : ℝ))
                ≤ 16000 * z ^ ((1:ℝ)/5) * (N ^ (-(2:ℝ)/5 * (r : ℝ)) * N ^ (-(ε / 10) * (r : ℝ))) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = (16000 * N ^ (-(2:ℝ)/5 * (r : ℝ))) * (z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ))) := by ring
              _ ≤ (1 / 8) * (z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ))) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (1 / 8) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by ring
    -- Split integral into f1 (|t| ≤ N^(1/4)), f2 (all t, using E_in), f3 (|t| > z^2)
    set T1 : ℝ := N ^ ((1:ℝ)/4)
    set T2 : ℝ := z ^ 2
    have hT1_pos : 0 < T1 := Real.rpow_pos_of_pos hb.hN_pos _
    have hT2_pos : 0 < T2 := by positivity
    have hker := boxcar4_kernel_decay hΔ0 hΔ1 hδ0 hδ1
    obtain ⟨htail_int, htail_eq⟩ := integral_indicator_tail_rpow hT2_pos (by norm_num : -(15:ℝ)/4 < -1)
    let f1 : ℝ → ℝ := Set.indicator (Set.Icc (-T1) T1)
      (fun _ => 1296 * C_ζ * (1 + T1) ^ δ0 * z ^ (1 / 2 + δ0) * (3 * N ^ (-(1:ℝ)/10 - ε)) ^ r)
    let f2 : ℝ → ℝ := fun t => (1296 * C_ζ * z ^ (1 / 2 + δ0) * E_in) * ((1 + |t|) ^ δ0 / (1 + Δ0 * |t|) ^ 4)
    let f3 : ℝ → ℝ := fun t => (2592 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(4:ℝ))) *
      Set.indicator {u : ℝ | T2 < |u|} (fun u => |u| ^ (-(15:ℝ)/4)) t
    have hpt : ∀ t : ℝ, ‖g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        f1 t + f2 t + f3 t := fun t => by
      set s : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hb1 := hb1_crit t
      have hf1_nn : 0 ≤ f1 t := Set.indicator_nonneg (fun _ _ => by positivity) _
      have hf2_nn : 0 ≤ f2 t := by dsimp only [f2]; positivity
      have hf3_nn : 0 ≤ f3 t := mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
      by_cases h1 : |t| ≤ T1
      · have hmem : t ∈ Set.Icc (-T1) T1 := abs_le.mp h1
        have hpow4 : ‖B1 Δ0 s‖ ^ 4 ≤ 1296 :=
          (pow_le_pow_left₀ (norm_nonneg _) hb1 4).trans (by
            rw [div_pow, show (6 : ℝ) ^ 4 = 1296 by norm_num]
            exact div_le_self (by norm_num) (one_le_pow₀ (by linarith [mul_nonneg hΔ0.le (abs_nonneg t)])))
        have hle1 : ‖g_bc s * elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r s‖ ≤ f1 t := by
          dsimp only [g_bc, f1]; rw [Set.indicator_of_mem hmem, norm_mul, norm_mul, norm_mul, norm_pow,
            Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
          have hζ1 : ‖riemannZeta s‖ ≤ C_ζ * (1 + T1) ^ δ0 :=
            (hζ_bd t).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (add_nonneg zero_le_one (abs_nonneg t)) (by linarith) hδ0.le) (by linarith))
          have hsr : 1 / 2 ≤ s.re := by dsimp only [s]; simp; linarith
          rw [show 1296 * C_ζ * (1 + T1) ^ δ0 * z ^ (1 / 2 + δ0) * (3 * N ^ (-(1:ℝ)/10 - ε)) ^ r =
            (1296 * (C_ζ * (1 + T1) ^ δ0)) * z ^ (1 / 2 + δ0) * (3 * N ^ (-(1:ℝ)/10 - ε)) ^ r by ring]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hpow4 hζ1 (norm_nonneg _) (by norm_num))
              (Real.rpow_nonneg hz_pos.le _))
            (hes.htriv_half (fun _ => 1) s (fun _ => by simp) hsr)
            (norm_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)))
              (Real.rpow_nonneg hz_pos.le _))
        linarith
      · push Not at h1
        by_cases h2 : |t| ≤ T2
        · have hlog_t : Real.log (2 + |t|) ≤ 24 * (r : ℝ) * Real.log N := by
            have hz2 : 2 ≤ z := by linarith [hb.hN_exp, Real.add_one_le_exp (40000 : ℝ)]
            have h1' : 2 + |t| ≤ z ^ 3 := by
              have hzl : z ≤ z ^ 2 := by nlinarith
              calc 2 + |t| ≤ z ^ 2 + z ^ 2 := by linarith
                _ = 2 * z ^ 2 := by ring
                _ ≤ z * z ^ 2 := by gcongr
                _ = z ^ 3 := by ring
            have hrlog : 0 ≤ (r : ℝ) * Real.log N := mul_nonneg hr_pos.le (Real.log_nonneg hb.hN_ge1)
            calc _ ≤ Real.log (z ^ 3) := Real.log_le_log (by positivity) h1'
              _ = 3 * Real.log z := by rw [Real.log_pow]; norm_num
              _ ≤ 24 * (r : ℝ) * Real.log N := by linarith
          have hpow4 : ‖B1 Δ0 s‖ ^ 4 ≤ 1296 / (1 + Δ0 * |t|) ^ 4 := by
            calc _ ≤ (6 / (1 + Δ0 * |t|)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
              _ = 1296 / (1 + Δ0 * |t|) ^ 4 := by rw [div_pow]; norm_num
          have hle2 : ‖g_bc s * elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r s‖ ≤ f2 t := by
            dsimp only [g_bc, f2]; rw [norm_mul, norm_mul, norm_mul, norm_pow,
              Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
            have h12 : ‖B1 Δ0 s‖ ^ 4 * ‖riemannZeta s‖ ≤ (1296 / (1 + Δ0 * |t|) ^ 4) * (C_ζ * (1 + |t|) ^ δ0) :=
              mul_le_mul hpow4 (hζ_bd t) (norm_nonneg _) (by positivity)
            calc _ = (‖B1 Δ0 s‖ ^ 4 * ‖riemannZeta s‖) * z ^ (1 / 2 + δ0) *
                    ‖elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r s‖ := by ring
              _ ≤ ((1296 / (1 + Δ0 * |t|) ^ 4) * (C_ζ * (1 + |t|) ^ δ0)) * z ^ (1 / 2 + δ0) * E_in :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h12 (by positivity))
                    (hes.hcrit_one t h1.le hlog_t) (norm_nonneg _) (by positivity)
              _ = _ := by ring
          linarith
        · push Not at h2
          have ht_ge1 : 1 ≤ |t| := by linarith [one_le_pow₀ hz_ge1 (n := 2)]
          have hpow4 : ‖B1 Δ0 s‖ ^ 4 ≤ 1296 / (Δ0 ^ 4 * |t| ^ 4) := by
            calc _ ≤ (6 / (1 + Δ0 * |t|)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
              _ ≤ (6 / (Δ0 * |t|)) ^ 4 := pow_le_pow_left₀ (by positivity)
                  (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) 4
              _ = 1296 / (Δ0 ^ 4 * |t| ^ 4) := by rw [div_pow, mul_pow]; norm_num
          have he1 : ‖elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r s‖ ≤ 1 :=
            (hes.htriv_half (fun _ => 1) s (fun _ => by simp) (by simp [s]; linarith)).trans (pow_le_one₀ (by positivity) (by
              calc 3 * N ^ (-(1:ℝ)/10 - ε) ≤ N ^ ((1:ℝ)/10) * N ^ (-(1:ℝ)/10 - ε) := by gcongr
                _ = N ^ (-ε) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
                _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb.hN_ge1 (by linarith)))
          have hle3 : ‖g_bc s * elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r s‖ ≤ f3 t := by
            dsimp only [g_bc, f3]; rw [Set.indicator_of_mem (show T2 < |t| from h2),
              norm_mul, norm_mul, norm_mul, norm_pow,
              Complex.norm_cpow_eq_rpow_re_of_pos hz_pos, show s.re = 1 / 2 + δ0 by dsimp only [s]; simp]
            have h12 : ‖B1 Δ0 s‖ ^ 4 * ‖riemannZeta s‖ ≤ (1296 / (Δ0 ^ 4 * |t| ^ 4)) * (2 * C_ζ * |t| ^ ((1:ℝ)/4)) :=
              mul_le_mul hpow4 (hζ_weak t ht_ge1) (norm_nonneg _) (by positivity)
            calc _ = (‖B1 Δ0 s‖ ^ 4 * ‖riemannZeta s‖) * z ^ (1 / 2 + δ0) *
                    ‖elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r s‖ := by ring
              _ ≤ ((1296 / (Δ0 ^ 4 * |t| ^ 4)) * (2 * C_ζ * |t| ^ ((1:ℝ)/4))) * z ^ (1 / 2 + δ0) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h12 (by positivity)) he1 (norm_nonneg _) (by positivity)
              _ = (2592 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(4:ℝ))) * |t| ^ (-(15:ℝ)/4) := by
                  rw [Real.rpow_neg hΔ0.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
                  have : |t| ^ ((1:ℝ)/4) / |t| ^ 4 = |t| ^ (-(15:ℝ)/4) := by
                    rw [show |t| ^ 4 = |t| ^ (4:ℝ) by rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast],
                      ← Real.rpow_sub (by linarith : 0 < |t|)]; norm_num
                  linear_combination (2592 * C_ζ * z ^ (1 / 2 + δ0) / Δ0 ^ 4) * this
          linarith
    have hi1 : Integrable f1 :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
    have hi2 : Integrable f2 := hker.1.const_mul _
    have hi3 : Integrable f3 := htail_int.const_mul _
    have hnb0 : ‖∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ∫ t : ℝ, (f1 t + f2 t) + f3 t :=
      (MeasureTheory.norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) ((hi1.add hi2).add hi3) (Filter.Eventually.of_forall hpt))
    have hI1 : ∫ t : ℝ, f1 t = (2 * T1) * (1296 * C_ζ * (1 + T1) ^ δ0 * z ^ (1 / 2 + δ0) * (3 * N ^ (-(1:ℝ)/10 - ε)) ^ r) := by
      dsimp only [f1]; rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hI2 : ∫ t : ℝ, f2 t = (1296 * C_ζ * z ^ (1 / 2 + δ0) * E_in) * ∫ t : ℝ, (1 + |t|) ^ δ0 / (1 + Δ0 * |t|) ^ 4 :=
      integral_const_mul _ _
    have hI3 : ∫ t : ℝ, f3 t = (2592 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(4:ℝ))) * (2 * (-(T2 ^ (-(15:ℝ)/4 + 1)) / (-(15:ℝ)/4 + 1))) := by
      dsimp only [f3]; rw [integral_const_mul, htail_eq]
    have hnb : ‖∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        ((2 * T1) * (1296 * C_ζ * (1 + T1) ^ δ0 * z ^ (1 / 2 + δ0) * (3 * N ^ (-(1:ℝ)/10 - ε)) ^ r) +
         (1296 * C_ζ * z ^ (1 / 2 + δ0) * E_in) * ∫ t : ℝ, (1 + |t|) ^ δ0 / (1 + Δ0 * |t|) ^ 4) +
        (2592 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(4:ℝ))) * (2 * (-(T2 ^ (-(15:ℝ)/4 + 1)) / (-(15:ℝ)/4 + 1))) := by
      have h12 : ∫ t : ℝ, f1 t + f2 t = (∫ t : ℝ, f1 t) + (∫ t : ℝ, f2 t) := integral_add hi1 hi2
      have h123 : ∫ t : ℝ, (f1 t + f2 t) + f3 t = (∫ t : ℝ, f1 t + f2 t) + (∫ t : ℝ, f3 t) := integral_add (hi1.add hi2) hi3
      linarith
    have hpi : 1 / (2 * Real.pi) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    have hb1_f : 12 * Δ0 * ((1 / 6 : ℝ) * ((2 * T1) * (1296 * C_ζ * (1 + T1) ^ δ0 * z ^ (1 / 2 + δ0) * (3 * N ^ (-(1:ℝ)/10 - ε)) ^ r))) ≤
        (1 / 8 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
      have h1T : (1 + T1) ^ δ0 ≤ 2 * N ^ (δ0 / 4) := by
        have hT1_1 : 1 ≤ T1 := Real.one_le_rpow hb.hN_ge1 (by norm_num)
        calc (1 + T1) ^ δ0 ≤ (2 * T1) ^ δ0 := Real.rpow_le_rpow (by positivity) (by linarith) hδ0.le
          _ = 2 ^ δ0 * T1 ^ δ0 := Real.mul_rpow (by norm_num) hT1_pos.le
          _ ≤ 2 * N ^ (δ0 / 4) := by
              rw [show T1 ^ δ0 = N ^ (δ0 / 4) by dsimp only [T1]; rw [← Real.rpow_mul hb.hN_pos.le]; congr 1; ring]
              exact mul_le_mul_of_nonneg_right
                (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : δ0 ≤ 1)) (by positivity)
      have hzd : Δ0 * z ^ (1 / 2 + δ0) = z ^ ((1:ℝ)/5) * z ^ (-(1:ℝ)/2 + δ0) := by
        dsimp only [Δ0]; rw [← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]; congr 1; ring
      have hz_bd : z ^ (-(1:ℝ)/2 + δ0) ≤ N ^ (-(1:ℝ)/2 + δ0) :=
        (Real.rpow_le_rpow_of_nonpos hb.hN_pos hz_ge_N (by linarith))
      have hTN : T1 * N ^ (δ0 / 4) * N ^ (-(1:ℝ)/2 + δ0) ≤ N ^ (-(1:ℝ)/5) := by
        dsimp only [T1]; rw [← Real.rpow_add hb.hN_pos, ← Real.rpow_add hb.hN_pos]
        exact Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by dsimp only [δ0]; linarith)
      have h3r : (3 * N ^ (-(1:ℝ)/10 - ε)) ^ r ≤ N ^ (-ε * (r : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) (by
          calc 3 * N ^ (-(1:ℝ)/10 - ε) ≤ N ^ ((1:ℝ)/10) * N ^ (-(1:ℝ)/10 - ε) :=
                mul_le_mul_of_nonneg_right h3_le_N10 (Real.rpow_nonneg hb.hN_pos.le _)
            _ = N ^ (-ε) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring) r).trans_eq
          (by rw [← Real.rpow_natCast _ r, ← Real.rpow_mul hb.hN_pos.le])
      have hC_bd : 10368 * C_ζ * N ^ (-(1:ℝ)/5) ≤ 1 / 8 := by
        have h1d : 1 ≤ 1 / δ0 := (le_div_iff₀ hδ0).mpr (by linarith)
        have h2 : (8 * 10368 : ℝ) * C_ζ ≤ N ^ ((1:ℝ)/5) := by
          have hc : (8 * 10368 : ℝ) * C_ζ ≤ 10 ^ 7 * C_ζ / δ0 :=
            calc (8 * 10368 : ℝ) * C_ζ ≤ 10 ^ 7 * C_ζ * 1 := by linarith
              _ ≤ 10 ^ 7 * C_ζ * (1 / δ0) := mul_le_mul_of_nonneg_left h1d (by positivity)
              _ = 10 ^ 7 * C_ζ / δ0 := by ring
          exact hc.trans (hN_eps_big.trans (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith)))
        have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hb.hN_pos.le (-(1:ℝ)/5))
        rw [← Real.rpow_add hb.hN_pos, show (1:ℝ)/5 + -(1:ℝ)/5 = 0 by norm_num, Real.rpow_zero] at h3
        linarith
      calc _ = 5184 * C_ζ * (1 + T1) ^ δ0 * (T1 * (Δ0 * z ^ (1 / 2 + δ0))) * (3 * N ^ (-(1:ℝ)/10 - ε)) ^ r := by ring
        _ ≤ 5184 * C_ζ * (2 * N ^ (δ0 / 4)) * (T1 * (z ^ ((1:ℝ)/5) * N ^ (-(1:ℝ)/2 + δ0))) * N ^ (-ε * (r : ℝ)) := by
            rw [hzd]
            have hC0 : 0 ≤ 5184 * C_ζ := by linarith
            have hN0 : 0 ≤ z ^ ((1:ℝ)/5) := Real.rpow_nonneg hz_pos.le _
            have h3nn : 0 ≤ (3 * N ^ (-(1:ℝ)/10 - ε)) ^ r := pow_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hb.hN_pos.le _)) r
            have h1t_nn : 0 ≤ (1 + T1) ^ δ0 := Real.rpow_nonneg (by linarith) _
            have htz_nn : 0 ≤ T1 * (z ^ ((1:ℝ)/5) * z ^ (-(1:ℝ)/2 + δ0)) := mul_nonneg hT1_pos.le (mul_nonneg hN0 (Real.rpow_nonneg hz_pos.le _))
            have hmid1 : 5184 * C_ζ * (1 + T1) ^ δ0 ≤ 5184 * C_ζ * (2 * N ^ (δ0 / 4)) := mul_le_mul_of_nonneg_left h1T hC0
            have hmid2 : T1 * (z ^ ((1:ℝ)/5) * z ^ (-(1:ℝ)/2 + δ0)) ≤ T1 * (z ^ ((1:ℝ)/5) * N ^ (-(1:ℝ)/2 + δ0)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_bd hN0) hT1_pos.le
            exact mul_le_mul
              (mul_le_mul hmid1 hmid2 htz_nn (mul_nonneg hC0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hb.hN_pos.le _))))
              h3r h3nn (mul_nonneg (mul_nonneg hC0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hb.hN_pos.le _)))
                (mul_nonneg hT1_pos.le (mul_nonneg hN0 (Real.rpow_nonneg hb.hN_pos.le _))))
        _ = 10368 * C_ζ * (T1 * N ^ (δ0 / 4) * N ^ (-(1:ℝ)/2 + δ0)) * (z ^ ((1:ℝ)/5) * N ^ (-ε * (r : ℝ))) := by ring
        _ ≤ (10368 * C_ζ * N ^ (-(1:ℝ)/5)) * (z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hTN (by linarith))
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1
                (mul_le_mul_of_nonneg_right (by linarith : -ε ≤ -(ε / 10)) hr_pos.le)) (Real.rpow_nonneg hz_pos.le _))
              (mul_nonneg (Real.rpow_nonneg hz_pos.le _) (Real.rpow_nonneg hb.hN_pos.le _))
              (mul_nonneg (by linarith) (Real.rpow_nonneg hb.hN_pos.le _))
        _ ≤ (1 / 8) * (z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hC_bd (mul_nonneg (Real.rpow_nonneg hz_pos.le _) (Real.rpow_nonneg hb.hN_pos.le _))
        _ = _ := by ring
    have hb2_f : 12 * Δ0 * ((1 / 6 : ℝ) * ((1296 * C_ζ * z ^ (1 / 2 + δ0) * E_in) *
        ∫ t : ℝ, (1 + |t|) ^ δ0 / (1 + Δ0 * |t|) ^ 4)) ≤
        (1 / 8 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
      have hz_eq : z ^ (1 / 2 + δ0) * Δ0 ^ (-δ0) = z ^ ((1:ℝ)/5) * z ^ ((3:ℝ)/10 + (9:ℝ)/5 * δ0) := by
        rw [hΔ0_neg, ← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]; congr 1; ring
      have h1d : 1 ≤ 1 / δ0 := (le_div_iff₀ hδ0).mpr (by linarith)
      have hnn : 0 ≤ C_ζ * N ^ (-(ε / 2) * (r : ℝ)) * z ^ ((1:ℝ)/5) := by positivity
      have hc : (20736 : ℝ) ≤ (1 / 8 : ℝ) * (10 ^ 7 / δ0) :=
        calc (20736 : ℝ) ≤ (1 / 8 : ℝ) * 10 ^ 7 * 1 := by norm_num
          _ ≤ (1 / 8 : ℝ) * 10 ^ 7 * (1 / δ0) := mul_le_mul_of_nonneg_left h1d (by norm_num)
          _ = (1 / 8 : ℝ) * (10 ^ 7 / δ0) := by ring
      calc _ = 2592 * C_ζ * z ^ (1 / 2 + δ0) * E_in * (Δ0 * ∫ t : ℝ, (1 + |t|) ^ δ0 / (1 + Δ0 * |t|) ^ 4) := by ring
        _ ≤ 2592 * C_ζ * z ^ (1 / 2 + δ0) * E_in * (8 * Δ0 ^ (-δ0)) := mul_le_mul_of_nonneg_left hker.2 (by positivity)
        _ = 20736 * C_ζ * z ^ ((1:ℝ)/5) * (z ^ ((3:ℝ)/10 + (9:ℝ)/5 * δ0) * E_in) := by
            linear_combination 20736 * C_ζ * E_in * hz_eq
        _ ≤ 20736 * C_ζ * z ^ ((1:ℝ)/5) * N ^ (-(ε / 2) * (r : ℝ)) := mul_le_mul_of_nonneg_left hperron_key (by positivity)
        _ = 20736 * (C_ζ * N ^ (-(ε / 2) * (r : ℝ)) * z ^ ((1:ℝ)/5)) := by ring
        _ ≤ ((1 / 8 : ℝ) * (10 ^ 7 / δ0)) * (C_ζ * N ^ (-(ε / 2) * (r : ℝ)) * z ^ ((1:ℝ)/5)) :=
            mul_le_mul_of_nonneg_right hc hnn
        _ = (1 / 8) * z ^ ((1:ℝ)/5) * (10 ^ 7 * C_ζ / δ0 * N ^ (-(ε / 2) * (r : ℝ))) := by ring
        _ ≤ (1 / 8) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := mul_le_mul_of_nonneg_left h10C_le (by positivity)
    have hb3_f : 12 * Δ0 * ((1 / 6 : ℝ) * ((2592 * C_ζ * z ^ (1 / 2 + δ0) * Δ0 ^ (-(4:ℝ))) *
        (2 * (-(T2 ^ (-(15:ℝ)/4 + 1)) / (-(15:ℝ)/4 + 1))))) ≤
        (1 / 8 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
      rw [show -(15:ℝ)/4 + 1 = -(11:ℝ)/4 by norm_num]
      have hpw : Δ0 * z ^ (1 / 2 + δ0) * Δ0 ^ (-(4:ℝ)) * T2 ^ (-(11:ℝ)/4) ≤ z ^ ((1:ℝ)/5) * z ^ (-(2:ℝ)) := by
        have hΔm : Δ0 * Δ0 ^ (-(4:ℝ)) = Δ0 ^ (-(3:ℝ)) := by
          calc Δ0 * Δ0 ^ (-(4:ℝ)) = Δ0 ^ (1:ℝ) * Δ0 ^ (-(4:ℝ)) := by rw [Real.rpow_one]
            _ = Δ0 ^ (-(3:ℝ)) := by rw [← Real.rpow_add hΔ0]; norm_num
        rw [show Δ0 * z ^ (1 / 2 + δ0) * Δ0 ^ (-(4:ℝ)) = z ^ (1 / 2 + δ0) * (Δ0 * Δ0 ^ (-(4:ℝ))) by ring,
          hΔm, hΔ0_neg,
          show T2 = z ^ (2:ℝ) by dsimp only [T2]; rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast],
          ← Real.rpow_mul hz_pos.le, ← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos, ← Real.rpow_add hz_pos]
        exact Real.rpow_le_rpow_of_exponent_le hz_ge1 (by linarith)
      have hC_z2 : 4000 * C_ζ * z ^ (-(2:ℝ)) ≤ (1 / 8 : ℝ) * N ^ (-(ε / 10) * (r : ℝ)) := by
        have h1 : z ^ (-(2:ℝ)) ≤ N ^ (-(2:ℝ) * (r : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (pow_pos hb.hN_pos r) hsm (by norm_num)).trans_eq
            (by rw [← Real.rpow_natCast N r, ← Real.rpow_mul hb.hN_pos.le, show ((K ^ 2 : ℕ) : ℝ) = N from rfl]; ring_nf)
        have hc : 8 * 4000 * C_ζ ≤ 10 ^ 7 * C_ζ / δ0 := by
          have h1d : 1 ≤ 1 / δ0 := (le_div_iff₀ hδ0).mpr (by linarith)
          calc 8 * 4000 * C_ζ ≤ 10 ^ 7 * C_ζ * 1 := by linarith
            _ ≤ 10 ^ 7 * C_ζ * (1 / δ0) := mul_le_mul_of_nonneg_left h1d (by positivity)
            _ = 10 ^ 7 * C_ζ / δ0 := by ring
        have h2 : 8 * 4000 * C_ζ * N ^ (-(2:ℝ) * (r : ℝ)) ≤ 10 ^ 7 * C_ζ / δ0 * N ^ (-(ε / 2) * (r : ℝ)) :=
          mul_le_mul hc (Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by nlinarith)) (by positivity) (by positivity)
        have h3 : 8 * (4000 * C_ζ * z ^ (-(2:ℝ))) ≤ N ^ (-(ε / 10) * (r : ℝ)) :=
          calc 8 * (4000 * C_ζ * z ^ (-(2:ℝ))) = 8 * 4000 * C_ζ * z ^ (-(2:ℝ)) := by ring
            _ ≤ 8 * 4000 * C_ζ * N ^ (-(2:ℝ) * (r : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ _ := h2.trans h10C_le
        linarith
      calc _ = (41472 / 11 : ℝ) * C_ζ * (Δ0 * z ^ (1 / 2 + δ0) * Δ0 ^ (-(4:ℝ)) * T2 ^ (-(11:ℝ)/4)) := by ring
        _ ≤ 4000 * C_ζ * (z ^ ((1:ℝ)/5) * z ^ (-(2:ℝ))) :=
            calc (41472 / 11 : ℝ) * C_ζ * (Δ0 * z ^ (1 / 2 + δ0) * Δ0 ^ (-(4:ℝ)) * T2 ^ (-(11:ℝ)/4))
                ≤ 4000 * C_ζ * (Δ0 * z ^ (1 / 2 + δ0) * Δ0 ^ (-(4:ℝ)) * T2 ^ (-(11:ℝ)/4)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by linarith)) (by positivity)
              _ ≤ 4000 * C_ζ * (z ^ ((1:ℝ)/5) * z ^ (-(2:ℝ))) := mul_le_mul_of_nonneg_left hpw (by linarith)
        _ = z ^ ((1:ℝ)/5) * (4000 * C_ζ * z ^ (-(2:ℝ))) := by ring
        _ ≤ (1 / 8) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
            calc z ^ ((1:ℝ)/5) * (4000 * C_ζ * z ^ (-(2:ℝ)))
                ≤ z ^ ((1:ℝ)/5) * ((1 / 8 : ℝ) * N ^ (-(ε / 10) * (r : ℝ))) :=
                  mul_le_mul_of_nonneg_left hC_z2 (by positivity)
              _ = (1 / 8) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by ring
    have hline_b : 12 * Δ0 * ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (3 / 8 : ℝ) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul hpi hnb (norm_nonneg _) (by norm_num)) (by positivity : 0 ≤ 12 * Δ0)
      linarith
    have htri := norm_add_le ((B1 Δ0 1) ^ 4 * (z : ℂ) * elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r 1)
      ((1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
    calc 12 * Δ0 * ‖(B1 Δ0 1) ^ 4 * (z : ℂ) * elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r 1 +
            (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ 12 * Δ0 * ‖(B1 Δ0 1) ^ 4 * (z : ℂ) * elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r 1‖ +
          12 * Δ0 * ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, g_bc (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
            elemSym (mBlk K) (fun _ => 1) (qBlk K ε) (Finset.univ \ J) r (((1 / 2 + δ0 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := by
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ (1 / 8) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) +
          (3 / 8) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := add_le_add hres_b hline_b
      _ = (1 / 2) * z ^ ((1:ℝ)/5) * N ^ (-(ε / 10) * (r : ℝ)) := by ring
  exact hPartB

end BN02
end
