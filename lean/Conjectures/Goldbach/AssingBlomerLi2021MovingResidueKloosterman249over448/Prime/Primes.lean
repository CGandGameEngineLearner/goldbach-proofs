import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Elementary
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Parity
import Conjectures.Goldbach.AssingBlomerLi2021MovingResidueKloosterman249over448.Prime.Restriction
-- SPDX-License-Identifier: Apache-2.0

/-! ### MovingHB -/

/- Adapted from Bfi1986WellFactorable4over7AndShiftedConvolution in the BFI 1986 formalization
   of the Goldbach-Proofs contributors (Apache-2.0). -/

namespace Bfi47

open Finset ArithmeticFunction Filter
open scoped BigOperators Classical

noncomputable section

private theorem eventually_log_rpow_le_rpow_r (c δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (Real.log x) ^ c ≤ x ^ δ := by
  have ho := (isLittleO_log_rpow_rpow_atTop c hδ).bound zero_lt_one
  filter_upwards [ho, eventually_ge_atTop (Real.exp 2)] with x hx hxe
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxe
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)])
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog c),
    Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le δ), one_mul] at hx
  exact hx

private theorem nat_log_nonneg_l (k : ℕ) : 0 ≤ Real.log (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0)

private theorem nat_log_monotone_l : Monotone (fun k : ℕ => Real.log (k : ℝ)) := by
  intro k₁ k₂ hle
  rcases eq_or_ne k₁ 0 with rfl | hk₁
  · simpa using nat_log_nonneg_l k₂
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hk₁) (by exact_mod_cast hle)

private theorem dirConv_const_mul_left_r (c : ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    dirConv (fun k => c * f k) g n = c * dirConv f g n := by
  unfold dirConv; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dirConv_const_mul_right_r (c : ℂ) (f g : ℕ → ℂ) (n : ℕ) :
    dirConv f (fun k => c * g k) n = c * dirConv f g n := by
  rw [dirConv_comm, dirConv_const_mul_left_r, dirConv_comm]


set_option maxHeartbeats 1400000 in
/-- Heath–Brown reduction with a moving residue and uniform Type II input. -/
theorem moving_hb (ε A B : ℝ) (hε : 0 < ε) (hεl : ε ≤ 1/100) (hA : 0 < A)
    (hTypeII : ∃ B_L B_P : ℝ, 1 ≤ B_L ∧ 1 ≤ B_P ∧
      RawMotion (fun X k => IsRough ⌊(Real.log X)^B_P⌋₊ k) ε A B_L) :
    ∃ C_bfi : ℝ, 0 < C_bfi ∧
      ∀ (x Q : ℝ) (w : ℕ → ℝ) (a : ℤ), (a ≠ 0 ∧ (a.natAbs:ℝ) ≤ x*(Real.log x)^B) →
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ ((14 : ℝ) / 25 - ε) → IsWf Q w →
        |wfSum a x Q w| ≤ C_bfi * x / (Real.log x) ^ A := by
  let ε' : ℝ := ε / 1000
  have hε' : 0 < ε' := by unfold ε'; positivity
  have hε'_le : ε' ≤ 1 / 100 := by unfold ε'; linarith
  have hε'_le_ε : ε' ≤ ε := by unfold ε'; linarith
  let ε₂ : ℝ := ε' / 2
  have hε₂ : 0 < ε₂ := by dsimp only [ε₂]; positivity
  have hε₂_le : ε₂ ≤ 1 / 100 := by dsimp only [ε₂]; linarith
  obtain ⟨B_L, B_P, hBL1, hBP1, hTII⟩ := hTypeII
  have hBL_pos : 0 < B_L := by linarith
  have hBP_pos : 0 < B_P := by linarith
  let B_L_in : ℝ := 4 * B_L + 4
  have hBLin_pos : 0 < B_L_in := by dsimp only [B_L_in]; positivity
  obtain ⟨C_sm, hCsm, hSmall⟩ := moving_small_product_sum_bound hε₂ hε₂_le
  obtain ⟨X_ti, hXti_ge, hTypeI⟩ := moving_typeI_rough_sum_bound (A_out := A + 16) (B_v := A + 6) (B_P := B_P)
    hε₂ hε₂_le (by linarith) (by positivity) hBP1
  obtain ⟨X_mo, hXmo_ge, hMoSW⟩ := hasLogSW_monotone_rough_single (A + 6) B_L_in B_P
    (by positivity) hBLin_pos hBP_pos
  obtain ⟨X_mu, hXmu_ge, hMuSW⟩ := exists_hasLogSW_moebius_rough_single (A + 6) B_L_in B_P
    (by positivity) hBLin_pos hBP_pos
  refine moving_odd (fun x a => a ≠ 0 ∧ (a.natAbs:ℝ) ≤ x*(Real.log x)^B) ε A hε hA ?_
  intro b_bv hb_bv
  obtain ⟨X_tii, hXtii_ge, hTII_b⟩ := hTII b_bv hb_bv
  let X_base : ℝ := max X_tii (max (2 * X_ti) (max (2 * X_mo) (max (2 * X_mu) (Real.exp 20001))))
  have hev : ∀ᶠ x : ℝ in atTop,
      X_base ≤ x ∧
      (x / 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) ∧
      (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv ∧
      x ^ ((4 : ℝ) / 7 - ε') ≤ (x / 2) ^ ((4 : ℝ) / 7 - ε₂) ∧
      96 * (Real.log x) ^ (A + 5) ≤ 96 * (Real.log (x / 2)) ^ (A + 6) ∧
      (2 : ℝ) ^ (A + 15) ≤ Real.log (x / 2) ∧
      (Nat.log 2 ⌊x⌋₊ + 1 : ℝ) ≤ 2 * Real.log x ∧
      3 * (2 * Real.log x) ^ 4 * ((1 + Real.log x) ^ 2 + 1) ≤ (1 / 2 : ℝ) * (Real.log x) ^ 10 ∧
      4 * (Real.log x) ^ (B_P + A + 7) ≤ (1 / 8 : ℝ) * x ^ ((3 : ℝ) / 7) ∧
      3 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3) * (Real.log x) ^ (A + 5) ≤
        (1 / 4 : ℝ) * (x / 2) ^ (ε₂ / 50) := by
    have h0 : ∀ᶠ x : ℝ in atTop, X_base ≤ x := eventually_ge_atTop _
    have h1 : ∀ᶠ x : ℝ in atTop, (x / 2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with x hx
      have := Nat.lt_floor_add_one x; linarith
    have h1b : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) / (Real.log x) ^ b_bv := by
      filter_upwards [eventually_ge_atTop (Real.exp 20),
        eventually_log_rpow_le_rpow_r b_bv ((1 : ℝ) / 2) (by norm_num)] with x hx hle
      have hlog : 0 < Real.log x := by
        have := Real.log_le_log (Real.exp_pos 20) hx; rw [Real.log_exp] at this; linarith
      exact (one_le_div (by positivity)).mpr hle
    have h1c : ∀ᶠ x : ℝ in atTop, x ^ ((4 : ℝ) / 7 - ε') ≤ (x / 2) ^ ((4 : ℝ) / 7 - ε₂) := by
      have ht : Tendsto (fun x : ℝ => x ^ ε₂) atTop atTop := tendsto_rpow_atTop hε₂
      filter_upwards [(tendsto_atTop.mp ht) 2, eventually_ge_atTop (4 : ℝ)] with x hx h4
      have hxpos : 0 < x := by linarith
      have h2pow : (2 : ℝ) ^ ((4 : ℝ) / 7 - ε₂) ≤ 2 := by
        have h1' : (2 : ℝ) ^ ((4 : ℝ) / 7 - ε₂) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        simpa using h1'
      rw [Real.div_rpow hxpos.le (by norm_num), le_div_iff₀ (by positivity)]
      calc x ^ ((4 : ℝ) / 7 - ε') * (2 : ℝ) ^ ((4 : ℝ) / 7 - ε₂)
          ≤ x ^ ((4 : ℝ) / 7 - ε') * x ^ ε₂ := mul_le_mul_of_nonneg_left (h2pow.trans hx) (by positivity)
        _ = x ^ ((4 : ℝ) / 7 - ε₂) := by rw [← Real.rpow_add hxpos]; congr 1; dsimp only [ε₂]; ring
    have h1d : ∀ᶠ x : ℝ in atTop, 96 * (Real.log x) ^ (A + 5) ≤ 96 * (Real.log (x / 2)) ^ (A + 6) := by
      let B0 : ℝ := max 20 ((2 : ℝ) ^ (⌈A + 6⌉₊ + 1))
      filter_upwards [eventually_ge_atTop (Real.exp B0)] with x hx
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos B0) hx
      have hlog : B0 ≤ Real.log x := by rw [← Real.log_exp B0]; exact Real.log_le_log (Real.exp_pos B0) hx
      have hlog20 : 20 ≤ Real.log x := (le_max_left _ _).trans hlog
      have hlog_half : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hxpos.ne' (by norm_num)
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hhalf_pos : 0 < Real.log (x / 2) := by linarith
      have h2pow_le : (2 : ℝ) ^ (A + 5) ≤ Real.log (x / 2) := by
        have h1' : (2 : ℝ) ^ (A + 5) ≤ (2 : ℝ) ^ ((⌈A + 6⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.le_ceil (A + 6)])
        have h2' : (2 : ℝ) ^ ((⌈A + 6⌉₊ : ℕ) : ℝ) = (2 : ℝ) ^ (⌈A + 6⌉₊) := Real.rpow_natCast 2 _
        have h3' : (2 : ℝ) ^ (⌈A + 6⌉₊ + 1) = 2 * (2 : ℝ) ^ (⌈A + 6⌉₊) := by rw [pow_succ']
        have h4' : (2 : ℝ) ^ (⌈A + 6⌉₊ + 1) ≤ Real.log x := (le_max_right _ _).trans hlog
        linarith
      have hstep : (Real.log x) ^ (A + 5) ≤ (Real.log (x / 2)) ^ (A + 6) := by
        calc (Real.log x) ^ (A + 5)
            ≤ (2 * Real.log (x / 2)) ^ (A + 5) := Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (A + 5) * (Real.log (x / 2)) ^ (A + 5) := Real.mul_rpow (by norm_num) hhalf_pos.le
          _ ≤ Real.log (x / 2) * (Real.log (x / 2)) ^ (A + 5) := mul_le_mul_of_nonneg_right h2pow_le (by positivity)
          _ = (Real.log (x / 2)) ^ (A + 6) := by
              conv_lhs => lhs; rw [← Real.rpow_one (Real.log (x / 2))]
              rw [← Real.rpow_add hhalf_pos]; congr 1; ring
      exact mul_le_mul_of_nonneg_left hstep (by norm_num)
    have h1e : ∀ᶠ x : ℝ in atTop, (2 : ℝ) ^ (A + 15) ≤ Real.log (x / 2) := by
      filter_upwards [eventually_ge_atTop (2 * Real.exp ((2 : ℝ) ^ (A + 15)))] with x hx
      have hhalf : Real.exp ((2 : ℝ) ^ (A + 15)) ≤ x / 2 := by linarith
      rw [← Real.log_exp ((2 : ℝ) ^ (A + 15))]
      exact Real.log_le_log (Real.exp_pos _) hhalf
    have h4 : ∀ᶠ x : ℝ in atTop, (Nat.log 2 ⌊x⌋₊ + 1 : ℝ) ≤ 2 * Real.log x := by
      filter_upwards [eventually_ge_atTop (Real.exp 20)] with x hx
      have hlog : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx
      have hx1 : (1 : ℝ) ≤ x := by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)]
      have hX1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hpow : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ x :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊) ≤ (⌊x⌋₊ : ℝ)).trans
          (Nat.floor_le (by linarith))
      have hlog_le := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlog_le
      have hlog2 : (6 / 10 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith
    have h5 : ∀ᶠ x : ℝ in atTop,
        3 * (2 * Real.log x) ^ 4 * ((1 + Real.log x) ^ 2 + 1) ≤ (1 / 2 : ℝ) * (Real.log x) ^ 10 := by
      filter_upwards [eventually_ge_atTop (Real.exp 200)] with x hx
      have hlog : 200 ≤ Real.log x := by rw [← Real.log_exp 200]; exact Real.log_le_log (Real.exp_pos 200) hx
      have h1l : (1 + Real.log x) ^ 2 + 1 ≤ 5 * (Real.log x) ^ 2 := by nlinarith
      have h610 : 240 * (Real.log x) ^ 6 ≤ (1 / 2 : ℝ) * (Real.log x) ^ 10 := by
        have : (Real.log x) ^ 10 = (Real.log x) ^ 4 * (Real.log x) ^ 6 := by ring
        rw [this]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Real.log x) 6,
          show (480 : ℝ) ≤ (Real.log x) ^ 4 by nlinarith]
      calc 3 * (2 * Real.log x) ^ 4 * ((1 + Real.log x) ^ 2 + 1)
          ≤ 3 * (2 * Real.log x) ^ 4 * (5 * (Real.log x) ^ 2) := by gcongr
        _ = 240 * (Real.log x) ^ 6 := by ring
        _ ≤ (1 / 2 : ℝ) * (Real.log x) ^ 10 := h610
    have h6 : ∀ᶠ x : ℝ in atTop, 4 * (Real.log x) ^ (B_P + A + 7) ≤ (1 / 8 : ℝ) * x ^ ((3 : ℝ) / 7) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (B_P + A + 7) (show (0 : ℝ) < 3 / 7 by norm_num)).bound
        (show (0 : ℝ) < 1 / 32 by norm_num)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 20)] with x hx hx20
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
      have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith [Real.add_one_lt_exp (show (20 : ℝ) ≠ 0 by norm_num)])
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _), Real.norm_of_nonneg (by positivity)] at hx
      linarith only [hx]
    have h7 : ∀ᶠ x : ℝ in atTop,
        3 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3) * (Real.log x) ^ (A + 5) ≤
          (1 / 4 : ℝ) * (x / 2) ^ (ε₂ / 50) := by
      have ho := (isLittleO_log_rpow_rpow_atTop (A + 12) (show (0 : ℝ) < ε₂ / 50 by positivity)).bound
        (show 0 < (1 / 8 : ℝ) / (384 * C_sm + 1) by positivity)
      filter_upwards [ho, eventually_ge_atTop (Real.exp 20)] with x hx hx20
      have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20) hx20
      have hlog : 20 ≤ Real.log x := by rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hx20
      have hlog_pos : 0 < Real.log x := by linarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), Real.norm_of_nonneg (by positivity)] at hx
      have h2half : (1 / 2 : ℝ) * x ^ (ε₂ / 50) ≤ (x / 2) ^ (ε₂ / 50) := by
        have h1' : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (ε₂ / 50) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        rw [show x / 2 = (1 / 2 : ℝ) * x by ring, Real.mul_rpow (by norm_num) hxpos.le]
        exact mul_le_mul_of_nonneg_right (by simpa using h1') (by positivity)
      have hpow12 : (Real.log x) ^ 7 * (Real.log x) ^ (A + 5) = (Real.log x) ^ (A + 12) := by
        rw [← Real.rpow_natCast (Real.log x) 7, ← Real.rpow_add hlog_pos]; congr 1; push_cast; ring
      have h1l : (1 + Real.log x) ^ 3 ≤ (2 * Real.log x) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      calc 3 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3) * (Real.log x) ^ (A + 5)
          ≤ 3 * (2 * Real.log x) ^ 4 * (C_sm * (2 * Real.log x) ^ 3) * (Real.log x) ^ (A + 5) := by gcongr
        _ = (384 * C_sm) * ((Real.log x) ^ 7 * (Real.log x) ^ (A + 5)) := by ring
        _ ≤ (384 * C_sm + 1) * (Real.log x) ^ (A + 12) := by rw [hpow12]; nlinarith [show 0 ≤ (Real.log x) ^ (A + 12) by positivity]
        _ ≤ (384 * C_sm + 1) * ((1 / 8 : ℝ) / (384 * C_sm + 1) * x ^ (ε₂ / 50)) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * x ^ (ε₂ / 50)) := by field_simp [show 384 * C_sm + 1 ≠ 0 by positivity]; ring
        _ ≤ (1 / 4 : ℝ) * (x / 2) ^ (ε₂ / 50) := mul_le_mul_of_nonneg_left h2half (by norm_num)
    filter_upwards [h0, h1, h1b, h1c, h1d, h1e, h4, h5, h6, h7]
      with x h0' h1' h1b' h1c' h1d' h1e' h4' h5' h6' h7' using
        ⟨h0', h1', h1b', h1c', h1d', h1e', h4', h5', h6', h7'⟩
  have ha_limit := Mask.log_limit B (by positivity : 0 < ε/10000) (by linarith)
  obtain ⟨X_ev, hXev⟩ := eventually_atTop.mp (hev.and ha_limit)
  refine ⟨max X_ev (Real.exp 20001), (Real.exp_le_exp.mpr (by norm_num : (20 : ℝ) ≤ 20001)).trans (le_max_right _ _), ?_⟩
  intro x Q w a ha' hx D₀ hD₀Q hQactual hw v hv_le χ
  obtain ⟨ha, ha₀⟩ := ha'
  let X : ℕ := ⌊x⌋₊
  obtain ⟨he,hlea⟩ := hXev x ((le_max_left _ _).trans hx)
  obtain ⟨hx_base, hX_ge_half, hD₀_ge1, hQ_shift, hv_shift, h2A15_le, hlog2_le, hpoly_tii, hrough_dom, hpoly_sm⟩ :=
    he
  have hx_tii : X_tii ≤ x := (le_max_left _ _).trans hx_base
  have hx_ti : 2 * X_ti ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_base
  have hx_mo : 2 * X_mo ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx_base
  have hx_mu : 2 * X_mu ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hx_base
  have hx_e20001 : Real.exp 20001 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 20001) hx_e20001
  have hX_le_x : (X : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (by linarith) hX_ge_half
  have hQle : Q ≤ x ^ ((4:ℝ)/7-ε') :=
    hQactual.trans (Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hx_e20001, Real.add_one_le_exp 20001]) (by linarith only [hε'_le_ε]))
  have hab : (a.natAbs:ℝ) ≤ (X:ℝ)^(1+ε/10000) := by
    rw [Real.rpow_add hX_pos,Real.rpow_one]
    have hxl : 0 ≤ Real.log x := Real.log_nonneg
      (by linarith only [hx_e20001, Real.add_one_le_exp 20001])
    refine ha₀.trans ?_
    calc
      _ ≤ (2*(X:ℝ))*(Real.log x)^B :=
        mul_le_mul_of_nonneg_right (by linarith only [hX_ge_half]) (by positivity)
      _ = (X:ℝ)*(2*(Real.log x)^B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlea hX_pos.le
  have hX_ti : X_ti ≤ (X : ℝ) := (by linarith : X_ti ≤ x / 2).trans hX_ge_half
  have hX_mo : X_mo ≤ (X : ℝ) := (by linarith : X_mo ≤ x / 2).trans hX_ge_half
  have hX_mu : X_mu ≤ (X : ℝ) := (by linarith : X_mu ≤ x / 2).trans hX_ge_half
  have hX_ge4 : 4 ≤ X := by
    have : (4 : ℝ) ≤ x / 2 := by linarith [Real.add_one_lt_exp (show (20001 : ℝ) ≠ 0 by norm_num)]
    exact_mod_cast (this.trans hX_ge_half)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogx_ge : 20001 ≤ Real.log x := by rw [← Real.log_exp 20001]; exact Real.log_le_log (Real.exp_pos 20001) hx_e20001
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog_half_ge : 20000 ≤ Real.log (x / 2) := by
    rw [Real.log_div hx_pos.ne' (by norm_num)]; linarith [Real.log_two_lt_d9]
  have hlogX_ge20000 : 20000 ≤ Real.log (X : ℝ) := hlog_half_ge.trans (Real.log_le_log (by linarith) hX_ge_half)
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log x := Real.log_le_log hX_pos hX_le_x
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hQ1 : 1 ≤ Q := hD₀_ge1.trans hD₀Q.le
  let P₀ : ℕ := ⌊(Real.log (X : ℝ)) ^ B_P⌋₊
  have hP₀_le : (P₀ : ℝ) ≤ (Real.log (X : ℝ)) ^ B_P := Nat.floor_le (by positivity)
  have hP₀_ge4 : 4 ≤ P₀ := by
    refine Nat.le_floor ?_
    have h1 : (4 : ℝ) ≤ Real.log (X : ℝ) := by linarith
    exact h1.trans (by
      conv_lhs => rw [← Real.rpow_one (Real.log (X : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hBP1)
  set Qv : ℕ := ⌊Q / ((2 ^ v : ℕ) : ℝ)⌋₊
  have hQv_le_Xpow : (Qv : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂) := by
    have h2v1 : (1 : ℝ) ≤ ((2 ^ v : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow v 2 (by decide)
    calc (Qv : ℝ) ≤ Q / ((2 ^ v : ℕ) : ℝ) := Nat.floor_le (by positivity)
      _ ≤ Q := div_le_self (by linarith) h2v1
      _ ≤ x ^ ((4 : ℝ) / 7 - ε') := hQle
      _ ≤ (x / 2) ^ ((4 : ℝ) / 7 - ε₂) := hQ_shift
      _ ≤ (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂) := Real.rpow_le_rpow (by linarith) hX_ge_half (by dsimp only [ε₂]; linarith)
  have hQv_le_X : Qv ≤ X := by
    have h1' : (X : ℝ) ^ ((4 : ℝ) / 7 - ε₂) ≤ (X : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hX1 (show (4 : ℝ) / 7 - ε₂ ≤ 1 by dsimp only [ε₂]; linarith)
      rwa [Real.rpow_one] at this
    exact_mod_cast (hQv_le_Xpow.trans h1')
  set S_d := (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ))
  let lam_eff : ℕ → ℝ := fun d' =>
    if d' ∈ Finset.Icc 1 Qv ∧ Odd d' ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ) then w (2 ^ v * d') else 0
  have hlam_eff_le : ∀ d', |lam_eff d'| ≤ 1 := by
    intro d'; dsimp only [lam_eff]; split_ifs with h
    · refine hw.abs_le_one hQ1 (Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Finset.mem_Icc.mp h.1).1, ?_⟩)
      refine Nat.le_floor ?_
      have hd_le : (d' : ℝ) ≤ Q / ((2 ^ v : ℕ) : ℝ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp h.1).2 : (d' : ℝ) ≤ (Qv : ℝ)).trans (Nat.floor_le (by positivity))
      exact_mod_cast (le_div_iff₀' (by positivity : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ))).mp hd_le
    · simp
  have hSd_all : ∀ F : ℕ → ℂ,
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
      ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d' F := by
    intro F
    have hfilt : S_d = ((Finset.Icc 1 Qv).filter (fun d' => Nat.Coprime d' a.natAbs)).filter
        (fun d' => d' ∈ Finset.Icc 1 Qv ∧ Odd d' ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)) := by
      ext d'; simp only [S_d, Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun d' _ => by dsimp only [lam_eff]; split_ifs <;> simp
  have hSd_odd : ∀ F : ℕ → ℂ,
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
      ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d' F := by
    intro F
    have hfilt : S_d = ((Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs)).filter
        (fun d' => d' ∈ Finset.Icc 1 Qv ∧ Odd d' ∧ D₀ < ((2 ^ v * d' : ℕ) : ℝ)) := by
      ext d'; simp only [S_d, Finset.mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun d' _ => by dsimp only [lam_eff]; split_ifs <;> simp
  -- Step 1: Restrict `Λ` to `P₀`-rough integers via `vonMangoldt_sub_rough_sum_bound`!
  have hRough_drop :
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) -
       ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0)‖ ≤
      (1 / 8 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by
    have hsub :
        (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))) -
        (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0)) =
        ∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Nat.Coprime d' a.natAbs),
          (lam_eff d' : ℂ) * centeredErrZ a X d'
            (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) - if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ d' ∈ S_d,
          (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) -
          (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0) =
          (w (2 ^ v * d') : ℂ) * centeredErrZ a X d'
            (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) - if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0) := fun d' _ => by
        rw [← mul_sub, ← centeredErrZ_sub]
      rw [Finset.sum_congr rfl h1, hSd_all]
    rw [hsub]
    have hbd := vonMangoldt_sub_rough_sum_bound a (X := X) (Q := Qv) (by omega) (by omega : 2 ≤ P₀) χ lam_eff hlam_eff_le
    refine hbd.trans ?_
    have hQv47 : (Qv : ℝ) ≤ x ^ ((4 : ℝ) / 7) :=
      hQv_le_Xpow.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)).trans
        (Real.rpow_le_rpow hX_pos.le hX_le_x (by norm_num)))
    have hP₀x : (P₀ : ℝ) ≤ (Real.log x) ^ B_P :=
      hP₀_le.trans (Real.rpow_le_rpow hlogX_pos.le hlogX_le hBP_pos.le)
    have hpow_comb : (Real.log x) ^ B_P * Real.log x * Real.log x * (Real.log x) ^ (A + 5) =
        (Real.log x) ^ (B_P + A + 7) := by
      have h1 : Real.log x * Real.log x = (Real.log x) ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
      rw [mul_assoc ((Real.log x) ^ B_P), h1, ← Real.rpow_add hlogx_pos, ← Real.rpow_add hlogx_pos]
      congr 1; ring
    have hx_split : x ^ ((4 : ℝ) / 7) * x ^ ((3 : ℝ) / 7) = x := by
      rw [← Real.rpow_add hx_pos]; norm_num
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 2 * (Qv : ℝ) * (P₀ : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X : ℝ) * (Real.log x) ^ (A + 5)
        ≤ 2 * (x ^ ((4 : ℝ) / 7)) * ((Real.log x) ^ B_P) * (2 * Real.log x) * Real.log x * (Real.log x) ^ (A + 5) := by
          have hlog2R : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 2 * Real.log x := by push_cast; exact hlog2_le
          gcongr
      _ = x ^ ((4 : ℝ) / 7) * (4 * ((Real.log x) ^ B_P * Real.log x * Real.log x * (Real.log x) ^ (A + 5))) := by ring
      _ = x ^ ((4 : ℝ) / 7) * (4 * (Real.log x) ^ (B_P + A + 7)) := by rw [hpow_comb]
      _ ≤ x ^ ((4 : ℝ) / 7) * ((1 / 8 : ℝ) * x ^ ((3 : ℝ) / 7)) := mul_le_mul_of_nonneg_left hrough_dom (by positivity)
      _ = (1 / 8 : ℝ) * (x ^ ((4 : ℝ) / 7) * x ^ ((3 : ℝ) / 7)) := by ring
      _ = (1 / 8 : ℝ) * x := by rw [hx_split]
  -- Step 2: Set up `E_err`, `E_tii`, `L`, `L_in` and call `hb2_two_var_rough_bound` + `hb2_four_var_rough_bound`!
  let E_err : ℝ := C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3 + x / (Real.log x) ^ (A + 15)
  let E_tii : ℝ := (1 + Real.log (X : ℝ)) ^ 2 * (x / (Real.log x) ^ (A + 15))
  let L : ℝ := (Real.log (X : ℝ)) ^ B_L
  let L_in : ℝ := (Real.log (X : ℝ)) ^ B_L_in
  have hL1 : 1 ≤ L := Real.one_le_rpow (by linarith) hBL_pos.le
  have hLLin : L ≤ L_in := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [B_L_in]; linarith)
  have hdom_lift : 512 * (1 + Real.log (X : ℝ)) ^ 5 * L ^ 16 ≤ L_in ^ 4 := by
    have h16 : L ^ 16 = (Real.log (X : ℝ)) ^ (16 * B_L) := by
      dsimp only [L]; rw [← Real.rpow_natCast _ 16, ← Real.rpow_mul hlogX_pos.le]; congr 1; push_cast; ring
    have h4 : L_in ^ 4 = (Real.log (X : ℝ)) ^ (16 * B_L) * (Real.log (X : ℝ)) ^ 16 := by
      dsimp only [L_in, B_L_in]
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hlogX_pos.le, ← Real.rpow_natCast (Real.log (X : ℝ)) 16,
        ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
    rw [h16, h4]
    have h1l : (1 + Real.log (X : ℝ)) ^ 5 ≤ (2 * Real.log (X : ℝ)) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    have h516 : 512 * (2 * Real.log (X : ℝ)) ^ 5 ≤ (Real.log (X : ℝ)) ^ 16 := by
      have h1 : 512 * (2 * Real.log (X : ℝ)) ^ 5 = 16384 * (Real.log (X : ℝ)) ^ 5 := by ring
      have h2 : (Real.log (X : ℝ)) ^ 16 = (Real.log (X : ℝ)) ^ 11 * (Real.log (X : ℝ)) ^ 5 := by ring
      have h3' : (16384 : ℝ) ≤ (Real.log (X : ℝ)) ^ 11 := by
        have : (Real.log (X : ℝ)) ^ 1 ≤ (Real.log (X : ℝ)) ^ 11 := pow_le_pow_right₀ (by linarith) (by decide)
        linarith [pow_one (Real.log (X : ℝ))]
      rw [h1, h2]; gcongr
    calc 512 * (1 + Real.log (X : ℝ)) ^ 5 * (Real.log (X : ℝ)) ^ (16 * B_L)
        ≤ 512 * (2 * Real.log (X : ℝ)) ^ 5 * (Real.log (X : ℝ)) ^ (16 * B_L) := by gcongr
      _ ≤ (Real.log (X : ℝ)) ^ 16 * (Real.log (X : ℝ)) ^ (16 * B_L) := by gcongr
      _ = (Real.log (X : ℝ)) ^ (16 * B_L) * (Real.log (X : ℝ)) ^ 16 := mul_comm _ _
  have hhv_X : ((2 ^ v : ℕ) : ℝ) ≤ 96 * (Real.log (X : ℝ)) ^ (A + 6) :=
    hv_le.trans (hv_shift.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (Real.log_le_log (by linarith) hX_ge_half) (by positivity)) (by norm_num)))
  have hTypeI_log_cmp : (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 16) ≤ x / (Real.log x) ^ (A + 15) := by
    have hlog_ratio : Real.log x ≤ 2 * Real.log (X : ℝ) := by
      have h1 : Real.log (x / 2) = Real.log x - Real.log 2 := Real.log_div hx_pos.ne' (by norm_num)
      have h2 : Real.log (x / 2) ≤ Real.log (X : ℝ) := Real.log_le_log (by linarith) hX_ge_half
      linarith [Real.log_two_lt_d9]
    have hpow_le : (Real.log x) ^ (A + 15) ≤ (Real.log (X : ℝ)) ^ (A + 16) := by
      have h2le : (2 : ℝ) ^ (A + 15) ≤ Real.log (X : ℝ) :=
        h2A15_le.trans (Real.log_le_log (by linarith) hX_ge_half)
      calc (Real.log x) ^ (A + 15)
          ≤ (2 * Real.log (X : ℝ)) ^ (A + 15) := Real.rpow_le_rpow hlogx_pos.le hlog_ratio (by positivity)
        _ = (2 : ℝ) ^ (A + 15) * (Real.log (X : ℝ)) ^ (A + 15) := Real.mul_rpow (by norm_num) hlogX_pos.le
        _ ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 15) := mul_le_mul_of_nonneg_right h2le (by positivity)
        _ = (Real.log (X : ℝ)) ^ (A + 16) := by
            conv_lhs => lhs; rw [← Real.rpow_one (Real.log (X : ℝ))]
            rw [← Real.rpow_add hlogX_pos]; congr 1; ring
    exact div_le_div₀ hx_pos.le hX_le_x (by positivity) hpow_le
  have hCallSmall : ∀ (Y_raw : ℕ) (F : ℕ → ℂ),
      (Y_raw : ℝ) ≤ 64 * (X : ℝ) ^ (1 - ε₂ / 40) →
      (∀ n, Y_raw < n → F n = 0) →
      (∀ n, ‖F n‖ ≤ (n.divisors.card : ℝ) ^ 5 * (1 + Real.log (X : ℝ))) →
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F‖ ≤ E_err := by
    intro Y_raw F hYpow hFsupp hFnorm
    let F_tr : ℕ → ℂ := fun n => if n ≤ X then F n else 0
    have hcongr : ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F =
        ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' F_tr :=
      Finset.sum_congr rfl fun d' _ => by
        congr 1; exact centeredErrZ_congr fun n hn => by dsimp only [F_tr]; rw [ite_eq_left (Finset.mem_Icc.mp hn).2]
    rw [hcongr, hSd_all]
    have hQ47 : (Qv : ℝ) ≤ (X : ℝ) ^ ((4 : ℝ) / 7) :=
      hQv_le_Xpow.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    have h1 := hSmall a X (min X Y_raw) Qv F_tr lam_eff (by omega) (min_le_left _ _) hQv_le_X
      ((by exact_mod_cast min_le_right X Y_raw : ((min X Y_raw : ℕ) : ℝ) ≤ (Y_raw : ℝ)).trans hYpow) hQ47
      (fun n hn => by
        dsimp only [F_tr]; split_ifs with hXle
        · exact hFsupp n (by omega)
        · rfl)
      (fun n => by
        dsimp only [F_tr]; split_ifs
        · exact hFnorm n
        · rw [norm_zero]; positivity) hlam_eff_le
    exact h1.trans (by dsimp only [E_err]; linarith [show 0 ≤ x / (Real.log x) ^ (A + 15) by positivity])
  have hCallTypeI : ∀ (M K₁ K₂ : ℕ) (α : ℕ → ℂ) (wt : ℕ → ℝ),
      M ≤ X → 1 ≤ K₁ → K₂ ≤ X →
      (M : ℝ) ≤ 64 * (X : ℝ) ^ ((3 : ℝ) / 7 + ε₂ / 4) →
      (∀ m, m ∉ Finset.Icc 1 M → α m = 0) →
      (∀ m, ‖α m‖ ≤ (m.divisors.card : ℝ) ^ 2 * (1 + Real.log (X : ℝ))) →
      (∀ k, 0 ≤ wt k) → Monotone wt → wt K₂ ≤ 1 + Real.log (X : ℝ) →
      ‖∑ d' ∈ (Finset.Icc 1 Qv).filter (fun d' => Odd d' ∧ Nat.Coprime d' a.natAbs),
        (lam_eff d' : ℂ) * centeredErrZ a X d'
          (dirConv α (fun k => if k ∈ Finset.Icc K₁ K₂ ∧ IsRough P₀ k then χ (k : ZMod (2 ^ v)) * (wt k : ℂ) else 0))‖ ≤ E_err := by
    intro M K₁ K₂ α wt hMX hK₁ hK₂ hMpow hαs hαn hwn hwm hwK₂
    have hTI := hTypeI a v X Qv M K₁ K₂ P₀ χ α wt lam_eff hX_ti hQv_le_X hMX hK₁ hK₂
      (by omega : 2 ≤ P₀) hP₀_le hhv_X hMpow hQv_le_Xpow hαs hαn hwn hwm hwK₂ hlam_eff_le
    exact (hTI.trans hTypeI_log_cmp).trans (by
      dsimp only [E_err]; linarith [show 0 ≤ C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3 by positivity])
  have hCallTII : ∀ (M₁ K₁ : ℕ) (α_raw β_raw : ℕ → ℂ),
      1 ≤ M₁ → 1 ≤ K₁ →
      (X : ℝ) ^ ((1 : ℝ) / 3 - ε' / 40) ≤ (K₁ : ℝ) →
      (K₁ : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) →
      (X : ℝ) ^ (1 - ε' / 40) ≤ ((M₁ * K₁ : ℕ) : ℝ) →
      M₁ * K₁ ≤ X →
      (∀ m, m ∉ Finset.Icc M₁ (8 * M₁) → α_raw m = 0) →
      (∀ m, ‖α_raw m‖ ≤ (1 + Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 2) →
      (∀ k, k ∉ Finset.Icc K₁ (8 * K₁) → β_raw k = 0) →
      (∀ k, ‖β_raw k‖ ≤ (1 + Real.log (X : ℝ)) * (k.divisors.card : ℝ) ^ 2) →
      (∀ k, ¬ IsRough P₀ k → β_raw k = 0) →
      HasLogSW K₁ L β_raw →
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α_raw β_raw)‖ ≤ E_tii := by
    intro M₁ K₁ α_raw β_raw hM₁ hK₁ hK_lo hK_hi hMK_lo hMK_hi hαs hαn hβs hβn hβr hβsw
    let sR : ℝ := 1 + Real.log (X : ℝ)
    have hsR_ge1 : 1 ≤ sR := by dsimp only [sR]; linarith
    have hsR_pos : 0 < sR := by linarith
    let invS : ℂ := ((sR⁻¹ : ℝ) : ℂ)
    have hinvS_norm : ‖invS‖ ≤ 1 := by
      dsimp only [invS]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsR_pos)]
      exact inv_le_one_of_one_le₀ hsR_ge1
    let α' : ℕ → ℂ := fun m => invS * α_raw m
    let β' : ℕ → ℂ := fun k => invS * β_raw k
    have hscale_conv : ∀ n, dirConv α_raw β_raw n = ((sR ^ 2 : ℝ) : ℂ) * dirConv α' β' n := by
      intro n; dsimp only [α', β']; rw [dirConv_const_mul_left_r, dirConv_const_mul_right_r]
      have h1 : ((sR ^ 2 : ℝ) : ℂ) * (invS * (invS * dirConv α_raw β_raw n)) =
          (((sR ^ 2 * sR⁻¹ * sR⁻¹ : ℝ)) : ℂ) * dirConv α_raw β_raw n := by dsimp only [invS]; push_cast; ring
      have h2 : sR ^ 2 * sR⁻¹ * sR⁻¹ = 1 := by field_simp [hsR_pos.ne']
      rw [h1, h2, Complex.ofReal_one, one_mul]
    have hsum_scale :
        ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α_raw β_raw) =
        ((sR ^ 2 : ℝ) : ℂ) * ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv α' β') := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d' _ => ?_
      rw [centeredErrZ_congr (fun n _ => hscale_conv n), centeredErrZ_const_mul]; ring
    rw [hsum_scale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg sR)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg sR)
    have hk' := (Real.rpow_le_rpow_of_exponent_le hX1
      (by linarith only [hε'_le_ε] : (1:ℝ)/3-ε/40 ≤ 1/3-ε'/40)).trans hK_lo
    have hmk' := (Real.rpow_le_rpow_of_exponent_le hX1
      (by unfold ε'; linarith only [hε] : 1-ε/10000 ≤ 1-ε'/40)).trans hMK_lo
    exact hTII_b x Q w hx_tii a ha hab hD₀Q hQactual hw v hv_le M₁ (8 * M₁) K₁ (8 * K₁) α' β'
      hM₁ (by omega) le_rfl hK₁ (by omega) le_rfl hk' hK_hi hmk' hMK_hi
      (fun m hm => by dsimp only [α']; rw [hαs m hm, mul_zero])
      (fun m _ => by
        dsimp only [α', invS]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsR_pos)]
        calc sR⁻¹ * ‖α_raw m‖ ≤ sR⁻¹ * (sR * (m.divisors.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hαn m) (by positivity)
          _ = (m.divisors.card : ℝ) ^ 2 := by field_simp [hsR_pos.ne'])
      (fun k hk => by dsimp only [β']; rw [hβs k hk, mul_zero])
      (fun k _ => by
        dsimp only [β', invS]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsR_pos)]
        calc sR⁻¹ * ‖β_raw k‖ ≤ sR⁻¹ * (sR * (k.divisors.card : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (hβn k) (by positivity)
          _ = (k.divisors.card : ℝ) ^ 2 := by field_simp [hsR_pos.ne'])
      (fun k hk => by dsimp only [β']; rw [hβr k hk, mul_zero])
      (hβsw.scale hinvS_norm)
  have hSW_log : ∀ i : ℕ, 2 ^ i ≤ X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict X i (fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ) else 0)) := by
    intro i hiX hbig
    have hA1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hAB : 2 ^ i ≤ min X (2 ^ (i + 1) - 1) := le_min hiX (by rw [pow_succ']; omega)
    have hB2H : min X (2 ^ (i + 1) - 1) ≤ 2 * 2 ^ i := by
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      exact (min_le_right _ _).trans (by omega)
    have hBX : min X (2 ^ (i + 1) - 1) ≤ X := min_le_left _ _
    have hwB : Real.log ((min X (2 ^ (i + 1) - 1) : ℕ) : ℝ) ≤ 1 + Real.log (X : ℝ) := by
      have h1 : 0 < min X (2 ^ (i + 1) - 1) := by omega
      have := Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast hBX : ((min X (2 ^ (i + 1) - 1) : ℕ) : ℝ) ≤ (X : ℝ)); linarith
    refine hasLogSW_congr_r (fun k => ?_)
      (hMoSW X v (2 ^ i) (2 ^ i) (min X (2 ^ (i + 1) - 1)) P₀ χ (fun k => Real.log (k : ℝ))
        hX_mo hhv_X hbig hA1 hAB hB2H hBX (by omega : 2 ≤ P₀) hP₀_le nat_log_nonneg_l nat_log_monotone_l hwB)
    rw [dyadRestrict_eq_ite_Icc_r]
    by_cases h1 : k ∈ Finset.Icc (2 ^ i) (min X (2 ^ (i + 1) - 1)) <;> by_cases h2 : IsRough P₀ k <;>
      simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false]
  have hSW_one : ∀ i : ℕ, 2 ^ i ≤ X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict X i (fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) else 0)) := by
    intro i hiX hbig
    have hA1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hAB : 2 ^ i ≤ min X (2 ^ (i + 1) - 1) := le_min hiX (by rw [pow_succ']; omega)
    have hB2H : min X (2 ^ (i + 1) - 1) ≤ 2 * 2 ^ i := by
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      exact (min_le_right _ _).trans (by omega)
    have hsw := hMoSW X v (2 ^ i) (2 ^ i) (min X (2 ^ (i + 1) - 1)) P₀ χ (fun _ => (1 : ℝ))
      hX_mo hhv_X hbig hA1 hAB hB2H (min_le_left _ _) (by omega : 2 ≤ P₀) hP₀_le (fun _ => zero_le_one) monotone_const (by linarith)
    refine hasLogSW_congr_r (fun k => ?_) hsw
    rw [dyadRestrict_eq_ite_Icc_r]
    by_cases h1 : k ∈ Finset.Icc (2 ^ i) (min X (2 ^ (i + 1) - 1)) <;> by_cases h2 : IsRough P₀ k <;>
      simp only [h1, h2, and_self, and_false, false_and, ite_true, ite_false, Complex.ofReal_one, mul_one]
  have hSW_mu : ∀ i : ℕ, 2 ^ i ≤ Nat.sqrt X → (X : ℝ) ^ ((1 : ℝ) / 10) ≤ ((2 ^ i : ℕ) : ℝ) →
      HasLogSW (2 ^ i) L_in (dyadRestrict (Nat.sqrt X) i
        (fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) *
          (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0)) := by
    intro i hisq hbig
    have hA1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    have hAB : 2 ^ i ≤ min (Nat.sqrt X) (2 ^ (i + 1) - 1) := le_min hisq (by rw [pow_succ']; omega)
    have hB2H : min (Nat.sqrt X) (2 ^ (i + 1) - 1) ≤ 2 * 2 ^ i := by
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ']
      exact (min_le_right _ _).trans (by omega)
    refine hasLogSW_congr_r (fun k => ?_)
      (hMuSW X v (2 ^ i) (2 ^ i) (min (Nat.sqrt X) (2 ^ (i + 1) - 1)) P₀ χ
        hX_mu hhv_X hbig hA1 hAB hB2H ((min_le_left _ _).trans (Nat.sqrt_le_self X)) hP₀_ge4 hP₀_le)
    rw [dyadRestrict_eq_ite_Icc_r]
    by_cases h1 : k ∈ Finset.Icc (2 ^ i) (min (Nat.sqrt X) (2 ^ (i + 1) - 1)) <;> by_cases h2 : IsRough P₀ k
    · have hk_sq : k ≤ Nat.sqrt X := (Finset.mem_Icc.mp h1).2.trans (min_le_left _ _)
      have htm : Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k = (moebius k : ℝ) := by
        change (if k ≤ Nat.sqrt X then (moebius k : ℝ) else 0) = _; rw [ite_eq_left hk_sq]
      simp only [h1, h2, and_self, ite_true, htm, Complex.ofReal_intCast]
    · simp only [h1, h2, and_false, ite_true, ite_false]
    · simp only [h1, h2, false_and, ite_false]
    · simp only [h1, h2, and_false, ite_false]
  have hTerm2 := hb2_two_var_rough_bound hX_ge4 hε' hε'_le hL1 hLLin
    (by dsimp only [E_err]; positivity) (by dsimp only [E_tii]; positivity)
    S_d w lam_eff χ hSd_odd hCallSmall hCallTypeI hCallTII hSW_mu
  have hTerm4 := hb2_four_var_rough_bound hX_ge4 hε' hε'_le hL1 hLLin hdom_lift
    (by dsimp only [E_err]; positivity) (by dsimp only [E_tii]; positivity)
    S_d w lam_eff χ hSd_odd hCallSmall hCallTypeI hCallTII hSW_log hSW_one hSW_mu
  -- Combine via `isRough_twisted_vonMangoldt_eq_hbTwo`!
  let fLogR : ℕ → ℂ := fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) * (Real.log (k : ℝ) : ℂ) else 0
  let fOneR : ℕ → ℂ := fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) else 0
  let fMuR : ℕ → ℂ := fun k => if IsRough P₀ k then χ (k : ZMod (2 ^ v)) *
    (Goldbach.Dyadic2k.HighModulus.truncatedMoebius (Nat.sqrt X) k : ℂ) else 0
  have hhb_eq :
      ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0) =
      2 * (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLogR fMuR)) -
      (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLogR fMuR) (dirConv fOneR fMuR))) := by
    have hpt : ∀ d' ∈ S_d,
        (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0) =
        2 * ((w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLogR fMuR)) -
        ((w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLogR fMuR) (dirConv fOneR fMuR))) := by
      intro d' _
      have hc := centeredErrZ_congr (a := a) (X := X) (d := d')
        (fun n hn => isRough_twisted_vonMangoldt_eq_hbTwo (P₀ := P₀) (Finset.mem_Icc.mp hn).2 χ)
      rw [hc, centeredErrZ_sub, centeredErrZ_const_mul]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  let LX : ℕ := Nat.log 2 X + 1
  have hLX_le : (LX : ℝ) ≤ 2 * Real.log x := by dsimp only [LX]; push_cast; exact hlog2_le
  have hLX_ge1 : (1 : ℝ) ≤ (LX : ℝ) := by dsimp only [LX]; exact_mod_cast Nat.succ_pos _
  have hLX24 : (LX : ℝ) ^ 2 ≤ (LX : ℝ) ^ 4 := pow_le_pow_right₀ hLX_ge1 (by decide)
  have hLX4 : (LX : ℝ) ^ 4 ≤ (2 * Real.log x) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hLX_le 4
  have hRough_bd :
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0)‖ ≤
      (3 / 4 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by
    rw [hhb_eq]
    have hcomb : ‖2 * (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLogR fMuR)) -
          (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLogR fMuR) (dirConv fOneR fMuR)))‖ ≤
        3 * (LX : ℝ) ^ 4 * (C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3) +
        3 * (LX : ℝ) ^ 4 * (((1 + Real.log (X : ℝ)) ^ 2 + 1) * (x / (Real.log x) ^ (A + 15))) := by
      have h1 := norm_sub_le (2 * ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv fLogR fMuR))
        (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (dirConv (dirConv fLogR fMuR) (dirConv fOneR fMuR)))
      rw [norm_mul, Complex.norm_ofNat] at h1
      have hnn : 0 ≤ E_err + E_tii := by dsimp only [E_err, E_tii]; positivity
      have h2 : 2 * ((LX : ℝ) ^ 2 * (E_err + E_tii)) ≤ 2 * ((LX : ℝ) ^ 4 * (E_err + E_tii)) := by gcongr
      have heq : 3 * (LX : ℝ) ^ 4 * (E_err + E_tii) =
          3 * (LX : ℝ) ^ 4 * (C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3) +
          3 * (LX : ℝ) ^ 4 * (((1 + Real.log (X : ℝ)) ^ 2 + 1) * (x / (Real.log x) ^ (A + 15))) := by
        dsimp only [E_err, E_tii]; ring
      linarith only [h1, h2, hTerm2, hTerm4, heq]
    have hPartA : 3 * (LX : ℝ) ^ 4 * (C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3) ≤
        (1 / 4 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by
      have hX_split : (X : ℝ) ^ (1 - ε₂ / 50) = (X : ℝ) / (X : ℝ) ^ (ε₂ / 50) := by rw [Real.rpow_sub hX_pos, Real.rpow_one]
      have hhalf_X : (x / 2) ^ (ε₂ / 50) ≤ (X : ℝ) ^ (ε₂ / 50) := Real.rpow_le_rpow (by linarith) hX_ge_half (by positivity)
      have h1l : (1 + Real.log (X : ℝ)) ^ 3 ≤ (1 + Real.log x) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have hXeps_pos : (0 : ℝ) < (X : ℝ) ^ (ε₂ / 50) := by positivity
      have hpowA_pos : (0 : ℝ) < (Real.log x) ^ (A + 5) := by positivity
      calc 3 * (LX : ℝ) ^ 4 * (C_sm * (X : ℝ) ^ (1 - ε₂ / 50) * (1 + Real.log (X : ℝ)) ^ 3)
          = (3 * (LX : ℝ) ^ 4 * (C_sm * (1 + Real.log (X : ℝ)) ^ 3) * (Real.log x) ^ (A + 5)) /
              (X : ℝ) ^ (ε₂ / 50) * ((X : ℝ) / (Real.log x) ^ (A + 5)) := by
            rw [hX_split]; field_simp [hXeps_pos.ne', hpowA_pos.ne']
        _ ≤ (3 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3) * (Real.log x) ^ (A + 5)) /
              (X : ℝ) ^ (ε₂ / 50) * (x / (Real.log x) ^ (A + 5)) := by gcongr
        _ ≤ ((1 / 4 : ℝ) * (X : ℝ) ^ (ε₂ / 50)) / (X : ℝ) ^ (ε₂ / 50) * (x / (Real.log x) ^ (A + 5)) := by
            have hnum : 3 * (2 * Real.log x) ^ 4 * (C_sm * (1 + Real.log x) ^ 3) * (Real.log x) ^ (A + 5) ≤
                (1 / 4 : ℝ) * (X : ℝ) ^ (ε₂ / 50) := hpoly_sm.trans (mul_le_mul_of_nonneg_left hhalf_X (by norm_num))
            gcongr
        _ = (1 / 4 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by field_simp [hXeps_pos.ne']
    have hPartB : 3 * (LX : ℝ) ^ 4 * (((1 + Real.log (X : ℝ)) ^ 2 + 1) * (x / (Real.log x) ^ (A + 15))) ≤
        (1 / 2 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by
      have h1l : (1 + Real.log (X : ℝ)) ^ 2 + 1 ≤ (1 + Real.log x) ^ 2 + 1 := by
        have hle1 : 1 + Real.log (X : ℝ) ≤ 1 + Real.log x := by linarith only [hlogX_le]
        have hnn1 : 0 ≤ 1 + Real.log (X : ℝ) := by linarith only [hlogX_pos]
        have := pow_le_pow_left₀ hnn1 hle1 2; linarith only [this]
      have hcoef : 3 * (LX : ℝ) ^ 4 * ((1 + Real.log (X : ℝ)) ^ 2 + 1) ≤ (1 / 2 : ℝ) * (Real.log x) ^ 10 :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hLX4 (by norm_num)) h1l (by positivity) (by positivity)).trans hpoly_tii
      have hpow15 : (Real.log x) ^ (A + 15) = (Real.log x) ^ 10 * (Real.log x) ^ (A + 5) := by
        rw [← Real.rpow_natCast (Real.log x) 10, ← Real.rpow_add hlogx_pos]; congr 1; push_cast; ring
      have h10_ne : (Real.log x) ^ 10 ≠ 0 := by positivity
      calc 3 * (LX : ℝ) ^ 4 * (((1 + Real.log (X : ℝ)) ^ 2 + 1) * (x / (Real.log x) ^ (A + 15)))
          = (3 * (LX : ℝ) ^ 4 * ((1 + Real.log (X : ℝ)) ^ 2 + 1)) * (x / (Real.log x) ^ (A + 15)) := by ring
        _ ≤ ((1 / 2 : ℝ) * (Real.log x) ^ 10) * (x / (Real.log x) ^ (A + 15)) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
        _ = (1 / 2 : ℝ) * (x / (Real.log x) ^ (A + 5)) := by rw [hpow15]; field_simp [h10_ne]
    linarith only [hcomb, hPartA, hPartB]
  -- Combine `hRough_drop` (`1/8`) + `hRough_bd` (`3/4`) ≤ `1`!
  have htri :
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ))‖ ≤
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) -
       ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0)‖ +
      ‖∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0)‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => χ (n : ZMod (2 ^ v)) * (Λ n : ℂ)) -
       ∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0))
      (∑ d' ∈ S_d, (w (2 ^ v * d') : ℂ) * centeredErrZ a X d' (fun n => if IsRough P₀ n then χ (n : ZMod (2 ^ v)) * (Λ n : ℂ) else 0))
  linarith only [htri, hRough_drop, hRough_bd, show (0 : ℝ) ≤ x / (Real.log x) ^ (A + 5) by positivity]

end
end Bfi47

/-! ### MovingFinish -/

/-! The prime distribution assertion of the moving-residue problem. -/
noncomputable section
namespace MovingKloosterman
open Finset Bfi47
open scoped Classical

def PrimeEstimate : Prop :=
  letI := Classical.propDecidable;
  (∀ (ε A B_exp : ℝ), 0 < ε → 0 < A → 0 ≤ B_exp →
    ∃ C_mr : ℝ, 0 < C_mr ∧
      ∀ (x Q : ℝ) (a : ℤ) (w : ℕ → ℝ),
        3 ≤ x → 1 ≤ Q → Q ≤ x ^ (((249 : ℝ) / 448) - ε) →
        a ≠ 0 → (Int.natAbs a : ℝ) ≤ x * ((Real.log x) ^ B_exp) →
        (∀ R S : ℝ, 1 ≤ R → 1 ≤ S → R * S = Q →
          ∃ α β : ℕ → ℝ,
            (∀ u : ℕ, (u = 0 ∨ R < (u : ℝ) → α u = 0) ∧ |α u| ≤ 1) ∧
            (∀ v : ℕ, (v = 0 ∨ S < (v : ℝ) → β v = 0) ∧ |β v| ≤ 1) ∧
            (∀ q ∈ Finset.Icc 1 ⌊Q⌋₊,
              w q = ∑ u ∈ q.divisors, α u * β (q / u))) →
        |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
          w q *
            ((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
                ArithmeticFunction.vonMangoldt n) -
             (1 / (Nat.totient q : ℝ)) *
              (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
                ArithmeticFunction.vonMangoldt n))| ≤
        C_mr * x / ((Real.log x) ^ A))

lemma moving_enough
    (hType : ∀ A : ℝ, 0 < A → ∃ B_L B_P : ℝ, 1 ≤ B_L ∧ 1 ≤ B_P ∧
      RawMotion (fun X k => IsRough ⌊(Real.log X)^B_P⌋₊ k) (1/1000) A B_L) :
    PrimeEstimate := by
  intro ε A B hε hA _
  obtain ⟨C,hC,h⟩ := moving_hb (1/1000) A B (by norm_num) (by norm_num) hA (hType A hA)
  refine ⟨C,hC,?_⟩
  intro x Q a w hx hq hQ ha hab hw
  have hQ' := hQ.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith only [hx] : 1 ≤ x) (by linarith only [hε] : 249/448-ε ≤ 14/25-1/1000))
  have he := h x Q w a ⟨ha,hab⟩ hx hq hQ' hw
  refine le_trans (le_of_eq (congrArg (fun y : ℝ => |y|) ?_)) he
  unfold wfSum
  refine sum_congr (filter_congr_decidable _ _ _) fun q _ => ?_
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· - ·) ?_ (congrArg₂ (· * ·) rfl ?_))
  · exact sum_congr (filter_congr_decidable _ _ _) fun _ _ => rfl
  · exact sum_congr (filter_congr_decidable _ _ _) fun _ _ => rfl

end MovingKloosterman
end
