import Mathlib
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHBlockCrit2H
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.Perron
import Conjectures.Cuts.Refute84e0ef4b7572763072dbdc18.RHPrimeSum

noncomputable section
namespace BH04
open Complex MeasureTheory Filter Topology Set Finset
open scoped Classical ArithmeticFunction

set_option maxHeartbeats 1200000 in
lemma E1Sum_crit_int_bound (hRH : RiemannHypothesis) {K k : ℕ} {δ0 : ℝ}
    (hK : Real.exp 20000 ≤ (K : ℝ)) (hkK : ((k + 1 : ℕ) : ℝ) ≤ Real.log ((K ^ 2 : ℕ) : ℝ))
    (hδ0 : 0 < δ0) (hδ1 : δ0 ≤ 1 / 4)
    {s : ℂ} (hs_lo : 1 / 2 + δ0 ≤ s.re) (hs_hi : s.re ≤ 1) :
    q00Blk K k * ‖(1 / (2 * Real.pi : ℂ)) *
      ∫ v : ℝ, ((B1 (aBox K) ((((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) - 1 - s)) ^ 4 *
        primeSum K (2 * K) (s + 1 - (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)) *
        primeSum (2 * K) (4 * K) (s + 1 - (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I))) *
        (-(deriv Z (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) / Z (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)) +
          1 / ((((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) - 1))‖ ≤
      (3 * 10 ^ 25 / δ0 ^ 6) * (Real.log ((K ^ 2 : ℕ) : ℝ)) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
        q00UB K k * ((K ^ 2 : ℕ) : ℝ) ^ (1 / 2 + δ0 - s.re) := by
  have hb := aBox_bounds hK
  have hqb := q_bounds hRH hK hkK
  set N : ℝ := ((K ^ 2 : ℕ) : ℝ)
  have hlogN_ge1 : 1 ≤ Real.log N := by linarith [hb.hlogN]
  have hlogt_ge : (1 / 2 : ℝ) ≤ Real.log (2 + |s.im|) := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |s.im| by linarith [abs_nonneg s.im])]
  have ha_14 : aBox K ≤ 1 / 4 := by linarith [hb.ha_small]
  set Sa : ℂ → ℂ := primeSum K (2 * K)
  set Sb : ℂ → ℂ := primeSum (2 * K) (4 * K)
  let F_b : ℂ → ℂ := fun z => (B1 (aBox K) (z - 1 - s)) ^ 4 * Sa (s + 1 - z) * Sb (s + 1 - z)
  let g : ℂ → ℂ := fun z => F_b z * (-(deriv Z z / Z z) + 1 / (z - 1))
  obtain ⟨hSa_split, hSb_split, hlog16K_le, hK_pow_N, hδ4_6, hδ_le1, hδ_le2⟩ :=
    E1Sum_crit_helpers hRH hK hδ0 hδ1
  have hint_bd : q00Blk K k * ‖(1 / (2 * Real.pi : ℂ)) *
      ∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (3 * 10 ^ 25 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
        q00UB K k * N ^ (1 / 2 + δ0 - s.re) := by
    have hinv_le : (aBox K)⁻¹ ≤ N ^ ((1:ℝ)/4) := by
      unfold aBox
      rw [mul_inv, show (N ^ (-(1:ℝ)/4))⁻¹ = N ^ ((1:ℝ)/4) by
        rw [show (-(1:ℝ)/4 : ℝ) = -((1:ℝ)/4) by ring, Real.rpow_neg hb.hN_pos.le, inv_inv]]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hlogN_ge1))
    have hlogK_a : Real.log (16 * (K : ℝ) + (aBox K)⁻¹) ≤ Real.log N := by
      have h16 : 16 * (K : ℝ) ≤ N / 2 := by change 16 * (K : ℝ) ≤ ((K ^ 2 : ℕ) : ℝ) / 2; rw [hb.hN_eq]; nlinarith [hb.hK_ge]
      have hN14 : N ^ ((1:ℝ)/4) ≤ N / 2 := by
        have hN34 : (2 : ℝ) ≤ N ^ ((3:ℝ)/4) := by
          have := Real.rpow_le_rpow (Real.exp_pos _).le hb.hN_exp (by norm_num : (0:ℝ) ≤ 3/4)
          rw [← Real.exp_mul] at this
          exact (by linarith [Real.add_one_le_exp (30000 : ℝ)] : (2:ℝ) ≤ Real.exp (40000 * (3/4))).trans this
        have : N = N ^ ((1:ℝ)/4) * N ^ ((3:ℝ)/4) := by
          have hp := (Real.rpow_add hb.hN_pos ((1:ℝ)/4) ((3:ℝ)/4)).symm
          rw [hp, show (1:ℝ)/4 + 3/4 = 1 by norm_num, Real.rpow_one]
        nlinarith [Real.rpow_nonneg hb.hN_pos.le ((1:ℝ)/4)]
      exact Real.log_le_log (by linarith [hb.hK_pos, inv_pos.mpr hb.ha0]) (by linarith)
    have ⟨hd0_int, hd0_bd⟩ := int_decay_box0 s.im
    have ⟨hd1_int, hd1_bd⟩ := int_decay_box1 (K := 16 * (K : ℝ)) (a := aBox K) (by linarith [hb.hK_ge]) hb.ha0 ha_14 s.im
    have ⟨hd2_int, hd2_bd⟩ := int_decay_box2 (K := 16 * (K : ℝ)) (a := aBox K) (by linarith [hb.hK_ge]) hb.ha0 ha_14 s.im
    set c0 : ℝ := 1296 * (1210 / δ0 ^ 2) * (432 * 864) * N ^ (1 / 2 + δ0 - s.re)
    set c1 : ℝ := 1296 * (1210 / δ0 ^ 2) * (16 * 10 ^ 7 / δ0 ^ 2 * 864) * Real.log N * N ^ (1 / 2 + δ0 - s.re)
    set c2 : ℝ := 1296 * (1210 / δ0 ^ 2) * (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * N ^ (1 / 4 + δ0 - s.re)
    have hpt : ∀ v : ℝ, ‖g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        c0 * (Real.log (2 + |v|) / (1 + |v - s.im|) ^ 2) +
        c1 * (Real.log (2 + |v|) * Real.log (16 * (K : ℝ) + |v - s.im|) /
          ((1 + |v - s.im|) * (1 + aBox K * |v - s.im|) ^ 4)) +
        c2 * (Real.log (2 + |v|) * (Real.log (16 * (K : ℝ) + |v - s.im|)) ^ 2 /
          (1 + aBox K * |v - s.im|) ^ 4) := fun v => by
      set z : ℂ := ((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I
      set u : ℂ := s + 1 - z
      have hu_re : u.re = s.re + 1 / 2 - δ0 := by simp [u, z]; ring
      have hu_im : |u.im| = |v - s.im| := by simp [u, z, abs_sub_comm]
      have hre_w : |(z - 1 - s).re| ≤ 3 / 2 := abs_le.mpr ⟨by simp [z]; linarith, by simp [z]; linarith⟩
      have hb1 := norm_B1_div_bound hb.ha0 (σ := (z - 1 - s).re) (by
        have hpos : 0 ≤ aBox K := hb.ha0.le
        nlinarith [hb.ha_small, hre_w, hpos]) (t := v - s.im)
      rw [show (((z - 1 - s).re : ℝ) : ℂ) + ((v - s.im : ℝ) : ℂ) * Complex.I = z - 1 - s by
        apply Complex.ext <;> simp [z]] at hb1
      have hpow4 : ‖B1 (aBox K) (z - 1 - s)‖ ^ 4 ≤ 1296 / (1 + aBox K * |v - s.im|) ^ 4 := by
        calc ‖B1 (aBox K) (z - 1 - s)‖ ^ 4 ≤ (6 / (1 + aBox K * |v - s.im|)) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hb1 4
          _ = 1296 / (1 + aBox K * |v - s.im|) ^ 4 := by rw [div_pow]; norm_num
      have hld := logDeriv_Z_bound_of_rh hRH hδ0 (by linarith : δ0 ≤ 1 / 2)
        (s := z) (by simp [z]) (by simp [z]; linarith)
      rw [show z.im = v by simp [z]] at hld
      have hzi_inv : ‖(1 : ℂ) / (z - 1)‖ ≤ 4 := by
        rw [norm_div, norm_one]
        have h1' : 1 / 4 ≤ ‖z - 1‖ := by
          have := Complex.abs_re_le_norm (z - 1)
          rw [Complex.sub_re, Complex.one_re, show z.re = 1 / 2 + δ0 by simp [z]] at this
          have hre_neg : 1 / 2 + δ0 - 1 < 0 := by linarith
          rw [abs_of_neg hre_neg] at this; linarith
        exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      have hlogv : (1 / 2 : ℝ) ≤ Real.log (2 + |v|) := by
        linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
          Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ 2 + |v| by linarith [abs_nonneg v])]
      have hmid : ‖-(deriv Z z / Z z) + 1 / (z - 1)‖ ≤ (1210 / δ0 ^ 2) * Real.log (2 + |v|) := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
        have h4 : (4 : ℝ) ≤ (10 / δ0 ^ 2) * Real.log (2 + |v|) := by
          have := mul_le_mul hδ_le1 hlogv (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)
          linarith [show 10 / δ0 ^ 2 * Real.log (2 + |v|) = 10 * (1 / δ0 ^ 2 * Real.log (2 + |v|)) by ring]
        have hc : 1200 / δ0 ^ 2 * Real.log (2 + |v|) + 10 / δ0 ^ 2 * Real.log (2 + |v|) =
            1210 / δ0 ^ 2 * Real.log (2 + |v|) := by ring
        linarith [add_le_add hld hzi_inv]
      have ⟨hMa, hEa⟩ := hSa_split u (by linarith) (by linarith)
      have ⟨hMb, hEb⟩ := hSb_split u (by linarith) (by linarith)
      rw [hu_im] at hMa hEa hMb hEb
      set Ma := mainTerm K (2 * K) ((K : ℝ) ^ (-(1:ℝ)/2)) u
      set Mb := mainTerm (2 * K) (4 * K) (((2 * K : ℕ) : ℝ) ^ (-(1:ℝ)/2)) u
      set Ea := Sa u - Ma
      set Eb := Sb u - Mb
      have hprod_split : ‖Sa u * Sb u‖ ≤ ‖Ma‖ * ‖Mb‖ + (‖Ea‖ * ‖Mb‖ + ‖Ma‖ * ‖Eb‖) + ‖Ea‖ * ‖Eb‖ := by
        rw [show Sa u = Ma + Ea by simp [Ea], show Sb u = Mb + Eb by simp [Eb],
          show (Ma + Ea) * (Mb + Eb) = Ma * Mb + Ea * Mb + Ma * Eb + Ea * Eb by ring]
        calc _ ≤ ‖Ma * Mb + Ea * Mb + Ma * Eb‖ + ‖Ea * Eb‖ := norm_add_le _ _
          _ ≤ ‖Ma * Mb + Ea * Mb‖ + ‖Ma * Eb‖ + ‖Ea * Eb‖ := by linarith [norm_add_le (Ma * Mb + Ea * Mb) (Ma * Eb)]
          _ ≤ ‖Ma * Mb‖ + ‖Ea * Mb‖ + ‖Ma * Eb‖ + ‖Ea * Eb‖ := by linarith [norm_add_le (Ma * Mb) (Ea * Mb)]
          _ = _ := by simp; ring
      have ht0 : ‖Ma‖ * ‖Mb‖ / (1 + aBox K * |v - s.im|) ^ 4 ≤
          (432 * 864) * N ^ (1 / 2 + δ0 - s.re) / (1 + |v - s.im|) ^ 2 := by
        have hkp : (K : ℝ) ^ (1 - u.re) * (K : ℝ) ^ (1 - u.re) = N ^ (1 / 2 + δ0 - s.re) := by
          rw [← Real.rpow_add hb.hK_pos, show (1 - u.re) + (1 - u.re) = 2 * (1 / 2 + δ0 - s.re) by linarith, hK_pow_N]
        have hden : 1 ≤ (1 + aBox K * |v - s.im|) ^ 4 := one_le_pow₀ (by linarith [mul_nonneg hb.ha0.le (abs_nonneg (v - s.im))])
        calc _ ≤ ‖Ma‖ * ‖Mb‖ := div_le_self (by positivity) hden
          _ ≤ (432 * (K : ℝ) ^ (1 - u.re) / (1 + |v - s.im|)) *
                (864 * (K : ℝ) ^ (1 - u.re) / (1 + |v - s.im|)) := mul_le_mul hMa hMb (norm_nonneg _) (by positivity)
          _ = (432 * 864) * ((K : ℝ) ^ (1 - u.re) * (K : ℝ) ^ (1 - u.re)) / (1 + |v - s.im|) ^ 2 := by
                have h1_im : 1 + |v - s.im| ≠ 0 := by linarith [abs_nonneg (v - s.im)]
                field_simp [h1_im]
          _ = (432 * 864) * N ^ (1 / 2 + δ0 - s.re) / (1 + |v - s.im|) ^ 2 := by rw [hkp]
      have ht1 : (‖Ea‖ * ‖Mb‖ + ‖Ma‖ * ‖Eb‖) / (1 + aBox K * |v - s.im|) ^ 4 ≤
          (16 * 10 ^ 7 / δ0 ^ 2 * 864) * Real.log N * N ^ (1 / 2 + δ0 - s.re) *
            Real.log (16 * (K : ℝ) + |v - s.im|) / ((1 + |v - s.im|) * (1 + aBox K * |v - s.im|) ^ 4) := by
        have hkp : (K : ℝ) ^ (1 / 2 + δ0 - u.re) * (K : ℝ) ^ (1 - u.re) ≤ N ^ (1 / 2 + δ0 - s.re) := by
          rw [← Real.rpow_add hb.hK_pos, show (1 / 2 + δ0 - u.re) + (1 - u.re) = 2 * (1 / 4 + 3 * δ0 / 2 - s.re) by linarith, hK_pow_N]
          exact Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith)
        have hln16 : 0 ≤ Real.log (16 * (K : ℝ) + |v - s.im|) := Real.log_nonneg (by linarith [hb.hK_ge, abs_nonneg (v - s.im)])
        have hEM : ‖Ea‖ * ‖Mb‖ + ‖Ma‖ * ‖Eb‖ ≤
            (16 * 10 ^ 7 / δ0 ^ 2 * 864) * Real.log N * ((K : ℝ) ^ (1 / 2 + δ0 - u.re) * (K : ℝ) ^ (1 - u.re)) *
              Real.log (16 * (K : ℝ) + |v - s.im|) / (1 + |v - s.im|) := by
          have h1 := mul_le_mul hEa hMb (norm_nonneg _) (by positivity)
          have h2 := mul_le_mul hMa hEb (norm_nonneg _) (by positivity)
          have : 0 ≤ Real.log N * ((K : ℝ) ^ (1 / 2 + δ0 - u.re) * (K : ℝ) ^ (1 - u.re)) *
              Real.log (16 * (K : ℝ) + |v - s.im|) / (1 + |v - s.im|) := by positivity
          have h12 := add_le_add h1 h2
          calc ‖Ea‖ * ‖Mb‖ + ‖Ma‖ * ‖Eb‖
              ≤ (8 * 10 ^ 7 / δ0 ^ 2 * (K : ℝ) ^ (1 / 2 + δ0 - u.re) * Real.log N * Real.log (16 * (K : ℝ) + |v - s.im|)) *
                    (864 * (K : ℝ) ^ (1 - u.re) / (1 + |v - s.im|)) +
                  (432 * (K : ℝ) ^ (1 - u.re) / (1 + |v - s.im|)) *
                    (16 * 10 ^ 7 / δ0 ^ 2 * (K : ℝ) ^ (1 / 2 + δ0 - u.re) * Real.log N * Real.log (16 * (K : ℝ) + |v - s.im|)) := h12
            _ = (16 * 10 ^ 7 / δ0 ^ 2 * 864) * Real.log N * ((K : ℝ) ^ (1 / 2 + δ0 - u.re) * (K : ℝ) ^ (1 - u.re)) *
                  Real.log (16 * (K : ℝ) + |v - s.im|) / (1 + |v - s.im|) := by ring
        calc _ ≤ ((16 * 10 ^ 7 / δ0 ^ 2 * 864) * Real.log N * N ^ (1 / 2 + δ0 - s.re) *
                Real.log (16 * (K : ℝ) + |v - s.im|) / (1 + |v - s.im|)) / (1 + aBox K * |v - s.im|) ^ 4 :=
              div_le_div_of_nonneg_right (hEM.trans (by
                have hpos_d : 0 ≤ (16 * 10 ^ 7 / δ0 ^ 2 * 864) * Real.log N := by positivity
                have h1 := mul_le_mul_of_nonneg_left hkp hpos_d
                have h2 := mul_le_mul_of_nonneg_right h1 hln16
                exact div_le_div_of_nonneg_right h2 (by linarith [abs_nonneg (v - s.im)]))) (by positivity)
          _ = _ := by rw [div_div]
      have ht2 : ‖Ea‖ * ‖Eb‖ / (1 + aBox K * |v - s.im|) ^ 4 ≤
          (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * N ^ (1 / 4 + δ0 - s.re) *
            (Real.log (16 * (K : ℝ) + |v - s.im|)) ^ 2 / (1 + aBox K * |v - s.im|) ^ 4 := by
        have hkp : (K : ℝ) ^ (1 / 2 + δ0 - u.re) * (K : ℝ) ^ (1 / 2 + δ0 - u.re) ≤ N ^ (1 / 4 + δ0 - s.re) := by
          rw [← Real.rpow_add hb.hK_pos, show (1 / 2 + δ0 - u.re) + (1 / 2 + δ0 - u.re) = 2 * (2 * δ0 - s.re) by linarith, hK_pow_N]
          exact Real.rpow_le_rpow_of_exponent_le hb.hN_ge1 (by linarith)
        have hlog16_nn : 0 ≤ Real.log (16 * (K : ℝ) + |v - s.im|) := Real.log_nonneg (by linarith [hb.hK_ge, abs_nonneg (v - s.im)])
        have hEE := mul_le_mul hEa hEb (norm_nonneg _)
          (mul_nonneg (mul_nonneg (by positivity) (by linarith : 0 ≤ Real.log N)) hlog16_nn)
        have hnum : ‖Ea‖ * ‖Eb‖ ≤ (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * N ^ (1 / 4 + δ0 - s.re) *
            (Real.log (16 * (K : ℝ) + |v - s.im|)) ^ 2 := by
          have heq1 : (8 * 10 ^ 7 / δ0 ^ 2 * (K : ℝ) ^ (1 / 2 + δ0 - u.re) * Real.log N * Real.log (16 * (K : ℝ) + |v - s.im|)) *
              (16 * 10 ^ 7 / δ0 ^ 2 * (K : ℝ) ^ (1 / 2 + δ0 - u.re) * Real.log N * Real.log (16 * (K : ℝ) + |v - s.im|)) =
              (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * ((K : ℝ) ^ (1 / 2 + δ0 - u.re) * (K : ℝ) ^ (1 / 2 + δ0 - u.re)) *
              (Real.log (16 * (K : ℝ) + |v - s.im|)) ^ 2 := by ring
          rw [heq1] at hEE
          exact hEE.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hkp (by positivity)) (sq_nonneg _))
        exact div_le_div_of_nonneg_right hnum (by positivity)
      dsimp only [g, F_b]; rw [norm_mul, norm_mul, norm_mul, norm_pow]
      calc ‖B1 (aBox K) (z - 1 - s)‖ ^ 4 * ‖Sa u‖ * ‖Sb u‖ * ‖-(deriv Z z / Z z) + 1 / (z - 1)‖
          = (‖B1 (aBox K) (z - 1 - s)‖ ^ 4 * ‖-(deriv Z z / Z z) + 1 / (z - 1)‖) * ‖Sa u * Sb u‖ := by
            rw [norm_mul]; ring
        _ ≤ ((1296 / (1 + aBox K * |v - s.im|) ^ 4) * ((1210 / δ0 ^ 2) * Real.log (2 + |v|))) *
              (‖Ma‖ * ‖Mb‖ + (‖Ea‖ * ‖Mb‖ + ‖Ma‖ * ‖Eb‖) + ‖Ea‖ * ‖Eb‖) :=
            mul_le_mul (mul_le_mul hpow4 hmid (norm_nonneg _) (by positivity)) hprod_split (norm_nonneg _) (by positivity)
        _ = 1296 * (1210 / δ0 ^ 2) * Real.log (2 + |v|) *
              (‖Ma‖ * ‖Mb‖ / (1 + aBox K * |v - s.im|) ^ 4 +
               (‖Ea‖ * ‖Mb‖ + ‖Ma‖ * ‖Eb‖) / (1 + aBox K * |v - s.im|) ^ 4 +
               ‖Ea‖ * ‖Eb‖ / (1 + aBox K * |v - s.im|) ^ 4) := by ring
        _ ≤ 1296 * (1210 / δ0 ^ 2) * Real.log (2 + |v|) *
              ((432 * 864) * N ^ (1 / 2 + δ0 - s.re) / (1 + |v - s.im|) ^ 2 +
               (16 * 10 ^ 7 / δ0 ^ 2 * 864) * Real.log N * N ^ (1 / 2 + δ0 - s.re) *
                 Real.log (16 * (K : ℝ) + |v - s.im|) / ((1 + |v - s.im|) * (1 + aBox K * |v - s.im|) ^ 4) +
               (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * N ^ (1 / 4 + δ0 - s.re) *
                 (Real.log (16 * (K : ℝ) + |v - s.im|)) ^ 2 / (1 + aBox K * |v - s.im|) ^ 4) := by
            have : 0 ≤ Real.log (2 + |v|) := by linarith
            gcongr
        _ = _ := by dsimp only [c0, c1, c2]; ring
    have hnorm_int : ‖∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        c0 * (16 * Real.log (2 + |s.im|)) +
        c1 * (64 * (Real.log (16 * (K : ℝ) + (aBox K)⁻¹)) ^ 2 *
          (Real.log (2 + |s.im|) + Real.log (16 * (K : ℝ) + (aBox K)⁻¹))) +
        c2 * (128 * (aBox K)⁻¹ * (Real.log (16 * (K : ℝ) + (aBox K)⁻¹)) ^ 2 *
          (Real.log (2 + |s.im|) + Real.log (16 * (K : ℝ) + (aBox K)⁻¹))) := by
      have hlogN_nn : 0 ≤ Real.log N := by linarith
      have hc0_nn : 0 ≤ c0 := by dsimp only [c0]; positivity
      have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; exact mul_nonneg (mul_nonneg (by positivity) hlogN_nn) (by positivity)
      have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity)
      let f0 : ℝ → ℝ := fun v => c0 * (Real.log (2 + |v|) / (1 + |v - s.im|) ^ 2)
      let f1 : ℝ → ℝ := fun v => c1 * (Real.log (2 + |v|) * Real.log (16 * (K : ℝ) + |v - s.im|) /
        ((1 + |v - s.im|) * (1 + aBox K * |v - s.im|) ^ 4))
      let f2 : ℝ → ℝ := fun v => c2 * (Real.log (2 + |v|) * (Real.log (16 * (K : ℝ) + |v - s.im|)) ^ 2 /
        (1 + aBox K * |v - s.im|) ^ 4)
      have hi0 : Integrable f0 := hd0_int.const_mul c0
      have hi1 : Integrable f1 := hd1_int.const_mul c1
      have hi2 : Integrable f2 := hd2_int.const_mul c2
      have hdom_int : Integrable (fun v => f0 v + f1 v + f2 v) := (hi0.add hi1).add hi2
      have hstep1 : ‖∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          ∫ v : ℝ, (f0 v + f1 v + f2 v) :=
        (MeasureTheory.norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom_int
            (Filter.Eventually.of_forall hpt))
      have hi01 : Integrable (fun v => f0 v + f1 v) := hi0.add hi1
      have hstep2 : ∫ v : ℝ, (f0 v + f1 v + f2 v) = (∫ v : ℝ, f0 v) + (∫ v : ℝ, f1 v) + (∫ v : ℝ, f2 v) := by
        have h1 := MeasureTheory.integral_add hi01 hi2
        have h2 := MeasureTheory.integral_add hi0 hi1
        exact h1.trans (congrArg (· + ∫ v : ℝ, f2 v) h2)
      rw [hstep2] at hstep1
      refine hstep1.trans ?_
      have hb0 : ∫ v : ℝ, f0 v ≤ c0 * (16 * Real.log (2 + |s.im|)) := by
        dsimp only [f0]; rw [MeasureTheory.integral_const_mul]; exact mul_le_mul_of_nonneg_left hd0_bd hc0_nn
      have hb1 : ∫ v : ℝ, f1 v ≤ c1 * (64 * (Real.log (16 * (K : ℝ) + (aBox K)⁻¹)) ^ 2 *
          (Real.log (2 + |s.im|) + Real.log (16 * (K : ℝ) + (aBox K)⁻¹))) := by
        dsimp only [f1]; rw [MeasureTheory.integral_const_mul]; exact mul_le_mul_of_nonneg_left hd1_bd hc1_nn
      have hb2 : ∫ v : ℝ, f2 v ≤ c2 * (128 * (aBox K)⁻¹ * (Real.log (16 * (K : ℝ) + (aBox K)⁻¹)) ^ 2 *
          (Real.log (2 + |s.im|) + Real.log (16 * (K : ℝ) + (aBox K)⁻¹))) := by
        dsimp only [f2]; rw [MeasureTheory.integral_const_mul]; exact mul_le_mul_of_nonneg_left hd2_bd hc2_nn
      linarith
    set W := (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 * N ^ (1 / 2 + δ0 - s.re)
    have hlogN_nn : 0 ≤ Real.log N := by linarith
    have hW_nn : 0 ≤ W := by dsimp only [W]; exact mul_nonneg (mul_nonneg (pow_nonneg hlogN_nn 12) (sq_nonneg _)) (by positivity)
    have hlog_add : Real.log (2 + |s.im|) + Real.log N ≤ 3 * Real.log N * Real.log (2 + |s.im|) := by nlinarith
    have hlt_1 : Real.log (2 + |s.im|) ≤ 2 * (Real.log (2 + |s.im|)) ^ 2 := by nlinarith
    have hc2_pow : N ^ (1 / 4 + δ0 - s.re) * (aBox K)⁻¹ ≤ N ^ (1 / 2 + δ0 - s.re) :=
      calc N ^ (1 / 4 + δ0 - s.re) * (aBox K)⁻¹ ≤ N ^ (1 / 4 + δ0 - s.re) * N ^ ((1:ℝ)/4) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = N ^ (1 / 2 + δ0 - s.re) := by rw [← Real.rpow_add hb.hN_pos]; congr 1; ring
    have hlog_nn : 0 ≤ Real.log (16 * (K : ℝ) + (aBox K)⁻¹) := Real.log_nonneg (by linarith [hb.hK_ge, inv_pos.mpr hb.ha0])
    have hδ2_4 : 1 / δ0 ^ 2 ≤ 1 / δ0 ^ 4 := hδ_le2
    have h0' : c0 * (16 * Real.log (2 + |s.im|)) ≤ (10 ^ 14 / δ0 ^ 6) * W := by
      dsimp only [c0]; have hln12 : 1 ≤ (Real.log N) ^ 12 := one_le_pow₀ hlogN_ge1
      have h1 : 1296 * (1210 / δ0 ^ 2) * (432 * 864) * N ^ (1 / 2 + δ0 - s.re) * (16 * Real.log (2 + |s.im|)) ≤
          1296 * (1210 / δ0 ^ 4) * (432 * 864) * 16 * (Real.log N) ^ 12 *
            (2 * (Real.log (2 + |s.im|)) ^ 2) * N ^ (1 / 2 + δ0 - s.re) := by
        have hA : 1296 * (1210 / δ0 ^ 2) * (432 * 864) * 16 ≤ 1296 * (1210 / δ0 ^ 4) * (432 * 864) * 16 := by
          rw [div_eq_mul_one_div 1210 (δ0 ^ 2), div_eq_mul_one_div 1210 (δ0 ^ 4)]
          have hmul := mul_le_mul_of_nonneg_left hδ2_4 (by norm_num : (0:ℝ) ≤ 1296 * 1210 * (432 * 864) * 16)
          linarith
        have hB := mul_le_mul (mul_le_mul hA hln12 zero_le_one (by positivity)) hlt_1 (by linarith) (by positivity)
        have hC := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hb.hN_pos.le (1 / 2 + δ0 - s.re))
        linarith
      calc _ ≤ 1296 * (1210 / δ0 ^ 4) * (432 * 864) * 16 * (Real.log N) ^ 12 *
              (2 * (Real.log (2 + |s.im|)) ^ 2) * N ^ (1 / 2 + δ0 - s.re) := h1
        _ = 18730002677760 * (W / δ0 ^ 4) := by dsimp only [W]; ring
        _ ≤ 10 ^ 14 * (W / δ0 ^ 6) :=
            mul_le_mul (by norm_num) (by
              rw [show W / δ0 ^ 4 = W * (1 / δ0 ^ 4) by ring, show W / δ0 ^ 6 = W * (1 / δ0 ^ 6) by ring]
              exact mul_le_mul_of_nonneg_left hδ4_6 hW_nn)
              (by positivity) (by norm_num)
        _ = (10 ^ 14 / δ0 ^ 6) * W := by ring
    have h1' : c1 * (64 * (Real.log (16 * (K : ℝ) + (aBox K)⁻¹)) ^ 2 *
          (Real.log (2 + |s.im|) + Real.log (16 * (K : ℝ) + (aBox K)⁻¹))) ≤ (10 ^ 21 / δ0 ^ 6) * W := by
      dsimp only [c1]; have hln4 : (Real.log N) ^ 4 ≤ (Real.log N) ^ 12 := pow_le_pow_right₀ hlogN_ge1 (by norm_num)
      have hterm1 : 1296 * (1210 / δ0 ^ 2) * (16 * 10 ^ 7 / δ0 ^ 2 * 864) * Real.log N * N ^ (1 / 2 + δ0 - s.re) *
              (64 * (Real.log (16 * (K : ℝ) + (aBox K)⁻¹)) ^ 2 *
                (Real.log (2 + |s.im|) + Real.log (16 * (K : ℝ) + (aBox K)⁻¹))) ≤
          1296 * (1210 / δ0 ^ 2) * (16 * 10 ^ 7 / δ0 ^ 2 * 864) * Real.log N * N ^ (1 / 2 + δ0 - s.re) *
              (64 * (Real.log N) ^ 2 * (3 * Real.log N * Real.log (2 + |s.im|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlogK_a 2) (by norm_num))
          (by linarith) (by linarith) (by positivity)) (by positivity)
      calc _ ≤ 1296 * (1210 / δ0 ^ 2) * (16 * 10 ^ 7 / δ0 ^ 2 * 864) * Real.log N * N ^ (1 / 2 + δ0 - s.re) *
              (64 * (Real.log N) ^ 2 * (3 * Real.log N * Real.log (2 + |s.im|))) := hterm1
        _ = (41622228172800000000 / δ0 ^ 4) * (Real.log N) ^ 4 * Real.log (2 + |s.im|) * N ^ (1 / 2 + δ0 - s.re) := by ring
        _ ≤ (41622228172800000000 / δ0 ^ 4) * (Real.log N) ^ 12 * (2 * (Real.log (2 + |s.im|)) ^ 2) * N ^ (1 / 2 + δ0 - s.re) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hln4 (by positivity)) hlt_1 (by linarith) (by positivity)) (by positivity)
        _ = (83244456345600000000) * (W / δ0 ^ 4) := by dsimp only [W]; ring
        _ ≤ 10 ^ 21 * (W / δ0 ^ 6) :=
            mul_le_mul (by norm_num) (by
              rw [show W / δ0 ^ 4 = W * (1 / δ0 ^ 4) by ring, show W / δ0 ^ 6 = W * (1 / δ0 ^ 6) by ring]
              exact mul_le_mul_of_nonneg_left hδ4_6 hW_nn)
              (by positivity) (by norm_num)
        _ = (10 ^ 21 / δ0 ^ 6) * W := by ring
    have h2' : c2 * (128 * (aBox K)⁻¹ * (Real.log (16 * (K : ℝ) + (aBox K)⁻¹)) ^ 2 *
          (Real.log (2 + |s.im|) + Real.log (16 * (K : ℝ) + (aBox K)⁻¹))) ≤ (2 * 10 ^ 25 / δ0 ^ 6) * W := by
      dsimp only [c2]; have hln5 : (Real.log N) ^ 5 ≤ (Real.log N) ^ 12 := pow_le_pow_right₀ hlogN_ge1 (by norm_num)
      have ha_inv_nn : 0 ≤ (aBox K)⁻¹ := inv_nonneg.mpr hb.ha0.le
      have hterm2 : 1296 * (1210 / δ0 ^ 2) * (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * N ^ (1 / 4 + δ0 - s.re) *
              (128 * (aBox K)⁻¹ * (Real.log (16 * (K : ℝ) + (aBox K)⁻¹)) ^ 2 *
                (Real.log (2 + |s.im|) + Real.log (16 * (K : ℝ) + (aBox K)⁻¹))) ≤
          1296 * (1210 / δ0 ^ 2) * (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * N ^ (1 / 4 + δ0 - s.re) *
              (128 * (aBox K)⁻¹ * (Real.log N) ^ 2 * (3 * Real.log N * Real.log (2 + |s.im|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlogK_a 2) (by positivity))
          (by linarith) (by linarith [hlog_nn]) (by positivity)) (by positivity)
      calc _ ≤ 1296 * (1210 / δ0 ^ 2) * (128 * 10 ^ 14 / δ0 ^ 4) * (Real.log N) ^ 2 * N ^ (1 / 4 + δ0 - s.re) *
              (128 * (aBox K)⁻¹ * (Real.log N) ^ 2 * (3 * Real.log N * Real.log (2 + |s.im|))) := hterm2
        _ = (1296 * 1210 * 128 * 128 * 3 * 10 ^ 14 / δ0 ^ 6) * (Real.log N) ^ 5 * Real.log (2 + |s.im|) *
              (N ^ (1 / 4 + δ0 - s.re) * (aBox K)⁻¹) := by ring
        _ ≤ (1296 * 1210 * 128 * 128 * 3 * 10 ^ 14 / δ0 ^ 6) * (Real.log N) ^ 12 * (2 * (Real.log (2 + |s.im|)) ^ 2) *
              N ^ (1 / 2 + δ0 - s.re) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hln5 (by positivity)) hlt_1 (by linarith) (by positivity))
              hc2_pow (by positivity) (by positivity)
        _ = (1296 * 1210 * 128 * 128 * 6 * 10 ^ 14) * (W / δ0 ^ 6) := by dsimp only [W]; ring
        _ ≤ (2 * 10 ^ 25) * (W / δ0 ^ 6) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 * 10 ^ 25 / δ0 ^ 6) * W := by ring
    have hsum_int : ‖∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ≤ (3 * 10 ^ 25 / δ0 ^ 6) * W := by
      have := mul_le_mul_of_nonneg_right (show (10 ^ 14 + 10 ^ 21 + 2 * 10 ^ 25 : ℝ) ≤ 3 * 10 ^ 25 by norm_num) (by positivity : 0 ≤ W / δ0 ^ 6)
      linarith [show (10 ^ 14 / δ0 ^ 6) * W + (10 ^ 21 / δ0 ^ 6) * W + (2 * 10 ^ 25 / δ0 ^ 6) * W =
        (10 ^ 14 + 10 ^ 21 + 2 * 10 ^ 25) * (W / δ0 ^ 6) by ring,
        show (3 * 10 ^ 25 / δ0 ^ 6) * W = (3 * 10 ^ 25) * (W / δ0 ^ 6) by ring]
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hpi : 1 / (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    calc q00Blk K k * (1 / (2 * Real.pi) * ‖∫ v : ℝ, g (((1 / 2 + δ0 : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖)
        ≤ q00UB K k * (1 * ((3 * 10 ^ 25 / δ0 ^ 6) * W)) :=
          mul_le_mul hqb.hq00_le (mul_le_mul hpi hsum_int (norm_nonneg _) (by norm_num)) (by positivity) (by unfold q00UB; positivity)
      _ = (3 * 10 ^ 25 / δ0 ^ 6) * (Real.log N) ^ 12 * (Real.log (2 + |s.im|)) ^ 2 *
            q00UB K k * N ^ (1 / 2 + δ0 - s.re) := by
          dsimp only [W]; rw [one_mul]; ring
  exact hint_bd

end BH04
end
