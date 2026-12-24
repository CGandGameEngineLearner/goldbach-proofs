import Mathlib
import Conjectures.CenterManuscripts.UnitArchimedeanLogBound.M076
import Conjectures.CenterManuscripts.UnitReducedCoordinates.MahlerBridge

/- SPDX-License-Identifier: Apache-2.0 -/

namespace UnitArchimedeanLogBoundAux

open NumberField Height Real LehmerDobrowolski UnitReducedCoordinates

private lemma nat_factorial_le_pow : ∀ r : ℕ, r.factorial ≤ r ^ r
  | 0 => by simp
  | r + 1 => by
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (r + 1)
      ((nat_factorial_le_pow r).trans (Nat.pow_le_pow_left (Nat.le_succ r) r))

private lemma two_pow_pred_le_factorial_sq : ∀ r : ℕ, 2 ^ (r - 1) ≤ r.factorial ^ 2
  | 0 => by simp
  | 1 => by simp
  | r + 2 => by
    have ih := two_pow_pred_le_factorial_sq (r + 1)
    have h1 : (r + 2) - 1 = (r + 1 - 1) + 1 := by omega
    rw [h1, pow_succ, Nat.factorial_succ, mul_pow]
    have hge2 : 2 ≤ (r + 2) ^ 2 := by rw [sq]; nlinarith
    calc 2 ^ (r + 1 - 1) * 2
        ≤ (r + 1).factorial ^ 2 * 2 := Nat.mul_le_mul_right 2 ih
      _ ≤ (r + 1).factorial ^ 2 * (r + 2) ^ 2 := Nat.mul_le_mul_left _ hge2
      _ = (r + 2) ^ 2 * (r + 1).factorial ^ 2 := Nat.mul_comm _ _

private lemma one_le_a_param (r : ℕ) :
    (1 : ℝ) ≤ (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1) := by
  rw [one_le_div (by positivity)]
  exact_mod_cast two_pow_pred_le_factorial_sq r

private lemma a_param_le {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1) ≤ 2 * ((s : ℝ) ^ 2 / 2) ^ r := by
  have h2r : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hfact : (r.factorial : ℝ) ^ 2 ≤ ((s : ℝ) ^ 2) ^ r := by
    have h1 : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast nat_factorial_le_pow r
    have h2 : (r : ℝ) ^ r ≤ (s : ℝ) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast hrs) r
    have h3 : (r.factorial : ℝ) ≤ (s : ℝ) ^ r := h1.trans h2
    calc (r.factorial : ℝ) ^ 2 ≤ ((s : ℝ) ^ r) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h3 2
      _ = ((s : ℝ) ^ 2) ^ r := by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [div_pow, mul_div_assoc', h2r]
  have hden : (0 : ℝ) < 2 * (2 : ℝ) ^ (r - 1) := by positivity
  rw [le_div_iff₀ hden]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (r - 1) := by positivity
  calc (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1) * (2 * (2 : ℝ) ^ (r - 1))
      = 2 * (r.factorial : ℝ) ^ 2 := by field_simp [hpos.ne']
    _ ≤ 2 * ((s : ℝ) ^ 2) ^ r := by linarith

private lemma log_cube_le_linear {t : ℝ} (ht : 1 ≤ t) : (Real.log t) ^ 3 ≤ 64 * t := by
  let u := Real.sqrt (Real.sqrt t)
  have ht0 : 0 ≤ t := by linarith
  have hst : 1 ≤ Real.sqrt t := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ht
  have hu1 : 1 ≤ u := by
    dsimp only [u]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hst
  have hu0 : 0 < u := by linarith
  have hu2 : u ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
  have hu4 : u ^ 4 = t := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt t) ^ 2 := by rw [hu2]
      _ = t := Real.sq_sqrt ht0
  have hlog : Real.log t = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]
    norm_num
  have hlu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have hlu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hcube : (Real.log u) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hlu0 hlu 3
  have hu34 : u ^ 3 ≤ u ^ 4 := by nlinarith [sq_nonneg u]
  rw [hlog]
  nlinarith [hu4, hu34, hcube]

private lemma p_mul_one_add_div_ge {p : ℕ} (hp : 1 ≤ p) {w : ℝ} (hw : 0 ≤ w) :
    1 + w ≤ (p : ℝ) * (1 + w / max 1 (Real.log (p : ℝ))) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hmax_pos : 0 < max (1 : ℝ) (Real.log (p : ℝ)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmax_le : max (1 : ℝ) (Real.log (p : ℝ)) ≤ (p : ℝ) :=
    max_le hp1 ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hdiv : 1 ≤ (p : ℝ) / max (1 : ℝ) (Real.log (p : ℝ)) :=
    (one_le_div hmax_pos).mpr hmax_le
  have h1 : w ≤ (p : ℝ) * (w / max (1 : ℝ) (Real.log (p : ℝ))) := by
    calc w = w * 1 := (mul_one w).symm
      _ ≤ w * ((p : ℝ) / max (1 : ℝ) (Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv hw
      _ = (p : ℝ) * (w / max (1 : ℝ) (Real.log (p : ℝ))) := by ring
  rw [mul_add, mul_one]
  linarith

private lemma absorb_log {H M L U : ℝ} (hH : 0 < H) (hM : 0 < M) (hL : 1 ≤ L)
    (hU : 0 < U) (h2M : 1 ≤ 2 * M)
    (hbound : H ≤ M * U * (1 + Real.log (L * max 1 H))) :
    H ≤ 2 * M * (Real.log (2 * M * L) + max 1 (Real.log U)) * U := by
  have hLpos : 0 < L := by linarith
  have h2ML : 1 ≤ 2 * M * L := by nlinarith
  have hlog2ML : 0 ≤ Real.log (2 * M * L) := Real.log_nonneg h2ML
  have hW : 1 ≤ max (1 : ℝ) (Real.log U) := le_max_left _ _
  by_cases hH1 : H ≤ 1
  · rw [max_eq_left hH1, mul_one] at hbound
    have hlogL : Real.log L ≤ Real.log (2 * M * L) :=
      Real.log_le_log hLpos (by nlinarith)
    have hMU : 0 ≤ M * U := by positivity
    have hstep1 : M * U * (1 + Real.log L) ≤
        M * U * (Real.log (2 * M * L) + max 1 (Real.log U)) :=
      mul_le_mul_of_nonneg_left (by linarith) hMU
    have hstep2 : M * U * (Real.log (2 * M * L) + max 1 (Real.log U)) ≤
        2 * M * (Real.log (2 * M * L) + max 1 (Real.log U)) * U := by
      have hsum_nn : 0 ≤ Real.log (2 * M * L) + max 1 (Real.log U) := by linarith
      nlinarith
    exact hbound.trans (hstep1.trans hstep2)
  · push Not at hH1
    rw [max_eq_right hH1.le] at hbound
    have hprod : L * H = (2 * M * L * U) * (H / (2 * M * U)) := by
      field_simp [hM.ne', hU.ne']
    have h2MLU : 0 < 2 * M * L * U := by positivity
    have hquot : 0 < H / (2 * M * U) := by positivity
    have hlog_eq : Real.log (L * H) =
        Real.log (2 * M * L) + Real.log U + Real.log (H / (2 * M * U)) := by
      rw [hprod, Real.log_mul h2MLU.ne' hquot.ne',
        Real.log_mul (by positivity : (2 * M * L : ℝ) ≠ 0) hU.ne']
    have hle1 : Real.log (H / (2 * M * U)) ≤ H / (2 * M * U) - 1 :=
      Real.log_le_sub_one_of_pos hquot
    have hlogU : Real.log U ≤ max (1 : ℝ) (Real.log U) := le_max_right _ _
    have h1 : 1 + Real.log (L * H) ≤
        Real.log (2 * M * L) + max 1 (Real.log U) + H / (2 * M * U) := by
      linarith
    have h2 : M * U * (1 + Real.log (L * H)) ≤
        M * U * (Real.log (2 * M * L) + max 1 (Real.log U)) + H / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M * U)
      have hsimp : M * U * (H / (2 * M * U)) = H / 2 := by field_simp [hM.ne', hU.ne']
      linarith
    linarith

private lemma mahlerLower_pos (d : ℕ) : 0 < mahlerLower d := by
  unfold mahlerLower
  split_ifs with h1 h2 h3 h4 h5
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have hd200 : (200 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 200 ≤ d by omega)
    have hlog : 0 < Real.log (3 * (d : ℝ)) := Real.log_pos (by linarith)
    positivity

private lemma factor_bound_ge2 {d : ℕ} (hd : 2 ≤ d) :
    15 * (1 + Real.pi / mahlerLower d) ≤ 85 * (d : ℝ) ^ 2 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hdiv : ∀ c : ℝ, 0 < c → Real.pi / c ≤ 3.15 / c := fun c hc =>
    div_le_div_of_nonneg_right hpi.le hc.le
  unfold mahlerLower
  split_ifs with h1 h2 h3 h4 h5
  · have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hc := hdiv 0.18 (by norm_num)
    nlinarith
  · have hd' : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 6 ≤ d by omega)
    have hc := hdiv 0.0166 (by norm_num)
    nlinarith
  · have hd' : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 8 ≤ d by omega)
    have hc := hdiv 0.0125 (by norm_num)
    nlinarith
  · have hd' : (10 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 10 ≤ d by omega)
    have hc := hdiv 0.0059 (by norm_num)
    nlinarith
  · have hd' : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 12 ≤ d by omega)
    have hc := hdiv 0.0039 (by norm_num)
    nlinarith
  · have hd' : (200 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 200 ≤ d by omega)
    have hcube : (Real.log (3 * (d : ℝ))) ^ 3 ≤ 64 * (3 * (d : ℝ)) :=
      log_cube_le_linear (by linarith)
    have hpi0 : 0 < Real.pi := Real.pi_pos
    rw [one_div, div_inv_eq_mul]
    nlinarith

private lemma three_pow_ge_linear : ∀ r : ℕ, 2 ≤ r → 3 * (r : ℝ) + 3 ≤ (3 : ℝ) ^ r
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by norm_num
  | r + 3, _ => by
    have ih := three_pow_ge_linear (r + 2) (by omega)
    rw [pow_succ]
    push_cast at ih ⊢
    nlinarith

private lemma poly_exp_ge2 {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    4.88 * (4 * (r : ℝ) + 10) * (2.16 + (d : ℝ) / 2 + ((r : ℝ) + 1) / 2) ≤
      ((r : ℝ) + 1) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r := by
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have h3a : (4 * (r : ℝ) + 10) * 3 ≤ 7 * ((r : ℝ) + 1) * (3 : ℝ) ^ r := by
    by_cases hr1 : r = 1
    · subst hr1; norm_num
    · have hr2 : 2 ≤ r := by omega
      have h3r : (9 : ℝ) ≤ (3 : ℝ) ^ r := by
        have := three_pow_ge_linear r hr2
        have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        linarith
      nlinarith
  have h3b : (4 * (r : ℝ) + 10) * 3 ≤ 14 * (3 : ℝ) ^ r := by
    by_cases hr1 : r = 1
    · subst hr1; norm_num
    · have hr2 : 2 ≤ r := by omega
      have h3r := three_pow_ge_linear r hr2
      nlinarith
  have hd2 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hd3 : (8 : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith
  have hd5 : (32 : ℝ) ≤ (d : ℝ) ^ 5 := by nlinarith
  have hd6a : 32 * (d : ℝ) ≤ (d : ℝ) ^ 6 := by nlinarith
  have hd6b : (64 : ℝ) ≤ (d : ℝ) ^ 6 := by nlinarith
  have hlin : 2.16 + (d : ℝ) / 2 + ((r : ℝ) + 1) / 2 ≤ 1.58 * (d : ℝ) + ((r : ℝ) + 1) / 2 := by
    linarith
  have hterm1 : 4.88 * 1.58 * (4 * (r : ℝ) + 10) * (d : ℝ) ≤
      0.57 * ((r : ℝ) + 1) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r := by
    have h1 : (4 * (r : ℝ) + 10) * (d : ℝ) ≤
        (7 / 3) * ((r : ℝ) + 1) * (3 : ℝ) ^ r * (d : ℝ) := by nlinarith
    have h2 : ((r : ℝ) + 1) * (3 : ℝ) ^ r * (d : ℝ) ≤
        ((r : ℝ) + 1) * (3 : ℝ) ^ r * ((d : ℝ) ^ 6 / 32) := by
      have : 0 ≤ ((r : ℝ) + 1) * (3 : ℝ) ^ r := by positivity
      nlinarith
    nlinarith
  have hterm2 : 2.44 * (4 * (r : ℝ) + 10) * ((r : ℝ) + 1) ≤
      0.18 * ((r : ℝ) + 1) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r := by
    have h1 : (4 * (r : ℝ) + 10) * ((r : ℝ) + 1) ≤
        (14 / 3) * (3 : ℝ) ^ r * ((r : ℝ) + 1) := by nlinarith
    have h2 : ((r : ℝ) + 1) * (3 : ℝ) ^ r ≤
        ((r : ℝ) + 1) * (3 : ℝ) ^ r * ((d : ℝ) ^ 6 / 64) := by
      have : 0 ≤ ((r : ℝ) + 1) * (3 : ℝ) ^ r := by positivity
      nlinarith
    nlinarith
  have hstep : 4.88 * (4 * (r : ℝ) + 10) * (2.16 + (d : ℝ) / 2 + ((r : ℝ) + 1) / 2) ≤
      4.88 * (4 * (r : ℝ) + 10) * (1.58 * (d : ℝ) + ((r : ℝ) + 1) / 2) :=
    mul_le_mul_of_nonneg_left hlin (by nlinarith)
  nlinarith

private lemma algebra_d1 {r : ℕ} (hr : 1 ≤ r) {H RT : ℝ} (hH : 0 < H) (hRT : 0 < RT)
    (hbound :
      let s := r + 1
      let a : ℝ := (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1)
      let c : ℝ := a / Real.log 2
      H ≤ 2 * (s : ℝ) * Matveev.CReal r * a * RT * (1 + Real.log (max 1 (2 * c * H)))) :
    let s := r + 1
    H ≤ (1 : ℝ) * (16 * (1 : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) *
      (1 + max 1 (Real.log RT)) * RT := by
  intro s
  set a : ℝ := (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1)
  set c : ℝ := a / Real.log 2
  have ha1 : 1 ≤ a := one_le_a_param r
  have ha_pos : 0 < a := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := div_pos ha_pos hlog2_pos
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have hr_le_s : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show r ≤ s by omega)
  set M : ℝ := 2 * (s : ℝ) * Matveev.CReal r * a
  set L : ℝ := max 1 (2 * c)
  have hCR1 : 1 ≤ Matveev.CReal r := by
    unfold Matveev.CReal
    have hp1 : (1 : ℝ) ≤ (30 : ℝ) ^ (r + 3) := one_le_pow₀ (by norm_num)
    have hp2 : (1 : ℝ) ≤ (r : ℝ) ^ (4.5 : ℝ) := Real.one_le_rpow hrR (by norm_num)
    have h12 : (1 : ℝ) ≤ (30 : ℝ) ^ (r + 3) * (r : ℝ) ^ (4.5 : ℝ) :=
      one_le_mul_of_one_le_of_one_le hp1 hp2
    nlinarith only [h12]
  have hM_pos : 0 < M := by positivity
  have h2M : 1 ≤ 2 * M := by
    have h1 : 1 ≤ (s : ℝ) * Matveev.CReal r := one_le_mul_of_one_le_of_one_le (by linarith) hCR1
    have h2 : 1 ≤ (s : ℝ) * Matveev.CReal r * a := one_le_mul_of_one_le_of_one_le h1 ha1
    dsimp only [M]
    linarith only [h2]
  have hL1 : 1 ≤ L := le_max_left _ _
  have hB_le : max 1 (2 * c * H) ≤ L * max 1 H := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le hL1 (le_max_left 1 H)
    · exact mul_le_mul (le_max_right 1 (2 * c)) (le_max_right 1 H) hH.le (by linarith)
  have hH_le : H ≤ M * RT * (1 + Real.log (L * max 1 H)) := by
    have hlogB : Real.log (max 1 (2 * c * H)) ≤ Real.log (L * max 1 H) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hB_le
    have hM_RT : 0 ≤ M * RT := by positivity
    calc H ≤ M * RT * (1 + Real.log (max 1 (2 * c * H))) := hbound
      _ ≤ M * RT * (1 + Real.log (L * max 1 H)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hlogB]) hM_RT
  have habs := absorb_log hH hM_pos hL1 hRT h2M hH_le
  have ha_ub : a ≤ 2 * ((s : ℝ) ^ 2 / 2) ^ r := a_param_le hr (by omega)
  have hCR_ub : Matveev.CReal r ≤ 37800 * (30 : ℝ) ^ r * (s : ℝ) ^ 5 := by
    unfold Matveev.CReal
    have hrpow : (r : ℝ) ^ (4.5 : ℝ) ≤ (s : ℝ) ^ 5 := by
      calc (r : ℝ) ^ (4.5 : ℝ) ≤ (r : ℝ) ^ ((5 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hrR (by norm_num)
        _ = (r : ℝ) ^ 5 := Real.rpow_natCast _ 5
        _ ≤ (s : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hr_le_s 5
    have h30 : (30 : ℝ) ^ (r + 3) = 27000 * (30 : ℝ) ^ r := by
      rw [pow_add]
      norm_num
      ring
    rw [h30]
    have hfac : 0 ≤ 1.4 * (27000 * (30 : ℝ) ^ r) := by positivity
    calc 1.4 * (27000 * (30 : ℝ) ^ r) * (r : ℝ) ^ (4.5 : ℝ)
        ≤ 1.4 * (27000 * (30 : ℝ) ^ r) * (s : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_left hrpow hfac
      _ = 37800 * (30 : ℝ) ^ r * (s : ℝ) ^ 5 := by ring
  have hM_ub : M ≤ (1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r *
      (16 * (s : ℝ)) ^ (2 * (s + 3)) := by
    have hexp : 2 * (s + 3) = 2 * r + 8 := by omega
    rw [hexp, pow_add]
    have hpow2r : (16 * (s : ℝ)) ^ (2 * r) = (256 * (s : ℝ) ^ 2) ^ r := by
      rw [pow_mul]
      congr 1
      ring
    have hpow8 : (16 * (s : ℝ)) ^ 8 = 4294967296 * (s : ℝ) ^ 8 := by ring
    rw [hpow2r, hpow8]
    have hM1 : M ≤ 2 * (s : ℝ) * (37800 * (30 : ℝ) ^ r * (s : ℝ) ^ 5) *
        (2 * ((s : ℝ) ^ 2 / 2) ^ r) := by
      dsimp only [M]
      have h1 := mul_le_mul_of_nonneg_left hCR_ub (by positivity : 0 ≤ 2 * (s : ℝ))
      exact mul_le_mul h1 ha_ub ha_pos.le (by positivity)
    have hcombine : (30 : ℝ) ^ r * ((s : ℝ) ^ 2 / 2) ^ r = (15 * (s : ℝ) ^ 2) ^ r := by
      rw [← mul_pow]
      congr 1
      ring
    have hratio : (15 * (s : ℝ) ^ 2) ^ r ≤ (1 / 16 : ℝ) ^ r * (256 * (s : ℝ) ^ 2) ^ r := by
      rw [← mul_pow]
      have hbase : 15 * (s : ℝ) ^ 2 ≤ (1 / 16 : ℝ) * (256 * (s : ℝ) ^ 2) := by
        have : 0 ≤ (s : ℝ) ^ 2 := by positivity
        linarith only [this]
      exact pow_le_pow_left₀ (by positivity) hbase r
    have hM2 : M ≤ 151200 * (s : ℝ) ^ 6 * ((1 / 16 : ℝ) ^ r * (256 * (s : ℝ) ^ 2) ^ r) := by
      calc M ≤ 2 * (s : ℝ) * (37800 * (30 : ℝ) ^ r * (s : ℝ) ^ 5) *
            (2 * ((s : ℝ) ^ 2 / 2) ^ r) := hM1
        _ = 151200 * (s : ℝ) ^ 6 * ((30 : ℝ) ^ r * ((s : ℝ) ^ 2 / 2) ^ r) := by ring
        _ = 151200 * (s : ℝ) ^ 6 * (15 * (s : ℝ) ^ 2) ^ r := by rw [hcombine]
        _ ≤ 151200 * (s : ℝ) ^ 6 * ((1 / 16 : ℝ) ^ r * (256 * (s : ℝ) ^ 2) ^ r) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
    have hs0 : (s : ℝ) ≠ 0 := by linarith only [hsR]
    have hcoeff : 151200 * (s : ℝ) ^ 6 ≤ (1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) *
        (4294967296 * (s : ℝ) ^ 8) := by
      have heq : (1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (4294967296 * (s : ℝ) ^ 8) =
          (4294967296 / 28000 : ℝ) * (s : ℝ) ^ 6 := by field_simp [hs0]
      rw [heq]
      have hnum : (151200 : ℝ) ≤ 4294967296 / 28000 := by norm_num
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    have hfac_nn : 0 ≤ (1 / 16 : ℝ) ^ r * (256 * (s : ℝ) ^ 2) ^ r := by positivity
    calc M ≤ 151200 * (s : ℝ) ^ 6 * ((1 / 16 : ℝ) ^ r * (256 * (s : ℝ) ^ 2) ^ r) := hM2
      _ ≤ ((1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (4294967296 * (s : ℝ) ^ 8)) *
            ((1 / 16 : ℝ) ^ r * (256 * (s : ℝ) ^ 2) ^ r) :=
          mul_le_mul_of_nonneg_right hcoeff hfac_nn
      _ = (1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r *
            ((256 * (s : ℝ) ^ 2) ^ r * (4294967296 * (s : ℝ) ^ 8)) := by ring
  have h2M_ub : 2 * M ≤ (16 * (s : ℝ)) ^ (2 * (s + 3)) := by
    have h1 : (1 / 16 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 / (s : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith only [hsR]
    have h3 : 2 * ((1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r) ≤ 1 := by
      have h12 : (1 / (s : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r ≤ 1 :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by simpa using h2)
      linarith only [h12]
    have hpow_nn : 0 ≤ (16 * (s : ℝ)) ^ (2 * (s + 3)) := by positivity
    calc 2 * M ≤ 2 * ((1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r *
          (16 * (s : ℝ)) ^ (2 * (s + 3))) := by linarith only [hM_ub]
      _ = (2 * ((1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r)) *
            (16 * (s : ℝ)) ^ (2 * (s + 3)) := by ring
      _ ≤ 1 * (16 * (s : ℝ)) ^ (2 * (s + 3)) := mul_le_mul_of_nonneg_right h3 hpow_nn
      _ = (16 * (s : ℝ)) ^ (2 * (s + 3)) := one_mul _
  have hL_ub : L ≤ (16 * (s : ℝ)) ^ (2 * r + 1) := by
    have h1 : (1 : ℝ) ≤ (16 * (s : ℝ)) ^ (2 * r + 1) := one_le_pow₀ (by linarith only [hsR])
    have h2c : 2 * c ≤ (16 * (s : ℝ)) ^ (2 * r + 1) := by
      have hlog2_ge : (0.5 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hc_le : 2 * c ≤ 4 * a := by
        dsimp only [c]
        rw [mul_div_assoc', div_le_iff₀ hlog2_pos]
        nlinarith only [hlog2_ge, ha_pos]
      have h4a : 4 * a ≤ 8 * ((s : ℝ) ^ 2 / 2) ^ r := by linarith only [ha_ub]
      have hpow : 8 * ((s : ℝ) ^ 2 / 2) ^ r ≤ (16 * (s : ℝ)) * (256 * (s : ℝ) ^ 2) ^ r := by
        have hstep : ((s : ℝ) ^ 2 / 2) ^ r ≤ (256 * (s : ℝ) ^ 2) ^ r :=
          pow_le_pow_left₀ (by positivity) (by nlinarith only [hsR]) r
        exact mul_le_mul (by linarith only [hsR]) hstep (by positivity) (by positivity)
      have heq : (16 * (s : ℝ)) ^ (2 * r + 1) = (16 * (s : ℝ)) * (256 * (s : ℝ) ^ 2) ^ r := by
        rw [pow_succ', pow_mul]
        congr 2
        ring
      linarith only [hc_le, h4a, hpow, heq]
    exact max_le h1 h2c
  have h2ML_ub : 2 * M * L ≤ (16 * (s : ℝ)) ^ (4 * r + 9) := by
    have hexp : 2 * (s + 3) + (2 * r + 1) = 4 * r + 9 := by omega
    rw [← hexp, pow_add]
    exact mul_le_mul h2M_ub hL_ub (by linarith only [hL1]) (by positivity)
  have hlog_ub : Real.log (2 * M * L) ≤ (4 * (r : ℝ) + 9) * (16 * (s : ℝ)) := by
    have h1 : Real.log (2 * M * L) ≤ Real.log ((16 * (s : ℝ)) ^ (4 * r + 9)) :=
      Real.log_le_log (by positivity) h2ML_ub
    rw [Real.log_pow] at h1
    have h2 : Real.log (16 * (s : ℝ)) ≤ 16 * (s : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith only [hsR])).trans (by linarith only [hsR])
    have hcast : ((4 * r + 9 : ℕ) : ℝ) = 4 * (r : ℝ) + 9 := by push_cast; ring
    rw [hcast] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hfinal_coeff : 2 * M * (1 + Real.log (2 * M * L)) ≤ (16 * (s : ℝ)) ^ (2 * (s + 3)) := by
    have h16r : (16 : ℝ) ≤ (16 : ℝ) ^ r := by
      have : (16 : ℝ) ^ 1 ≤ (16 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
      simpa using this
    have hlin : 2 * (1 + (4 * (r : ℝ) + 9) * (16 * (s : ℝ))) ≤
        28000 * (s : ℝ) ^ 2 * (16 : ℝ) ^ r := by
      have h4r : 4 * (r : ℝ) + 9 ≤ 13 * (s : ℝ) := by linarith only [hr_le_s, hsR]
      have hprod : (4 * (r : ℝ) + 9) * (16 * (s : ℝ)) ≤ 208 * (s : ℝ) ^ 2 := by
        nlinarith only [h4r, hsR]
      nlinarith only [hprod, h16r, hsR]
    have hdiv_le : 2 * ((1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r) *
        (1 + (4 * (r : ℝ) + 9) * (16 * (s : ℝ))) ≤ 1 := by
      have hpos : (0 : ℝ) < 28000 * (s : ℝ) ^ 2 * (16 : ℝ) ^ r := by positivity
      have hs0 : (s : ℝ) ≠ 0 := by linarith only [hsR]
      have heq : 2 * ((1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r) *
          (1 + (4 * (r : ℝ) + 9) * (16 * (s : ℝ))) =
          (2 * (1 + (4 * (r : ℝ) + 9) * (16 * (s : ℝ)))) /
            (28000 * (s : ℝ) ^ 2 * (16 : ℝ) ^ r) := by
        rw [one_div_pow]
        field_simp [hs0, (show (16 : ℝ) ^ r ≠ 0 by positivity)]
      rw [heq, div_le_one hpos]
      exact hlin
    have hlog_nn : 0 ≤ 1 + Real.log (2 * M * L) := by
      have hge1 : 1 ≤ 2 * M * L := one_le_mul_of_one_le_of_one_le h2M hL1
      linarith [Real.log_nonneg hge1]
    calc 2 * M * (1 + Real.log (2 * M * L))
        ≤ 2 * ((1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r *
            (16 * (s : ℝ)) ^ (2 * (s + 3))) * (1 + (4 * (r : ℝ) + 9) * (16 * (s : ℝ))) :=
          mul_le_mul (by linarith only [hM_ub]) (by linarith only [hlog_ub]) hlog_nn (by positivity)
      _ = (2 * ((1 / 28000 : ℝ) * (1 / (s : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r) *
            (1 + (4 * (r : ℝ) + 9) * (16 * (s : ℝ)))) * (16 * (s : ℝ)) ^ (2 * (s + 3)) := by ring
      _ ≤ 1 * (16 * (s : ℝ)) ^ (2 * (s + 3)) :=
          mul_le_mul_of_nonneg_right hdiv_le (by positivity)
      _ = (16 * (s : ℝ)) ^ (2 * (s + 3)) := one_mul _
  have hW1 : 1 ≤ max (1 : ℝ) (Real.log RT) := le_max_left _ _
  have hlog_nn : 0 ≤ Real.log (2 * M * L) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h2M hL1)
  have hsplit : Real.log (2 * M * L) + max 1 (Real.log RT) ≤
      (1 + Real.log (2 * M * L)) * (1 + max 1 (Real.log RT)) := by nlinarith only [hW1, hlog_nn]
  calc H ≤ 2 * M * (Real.log (2 * M * L) + max 1 (Real.log RT)) * RT := habs
    _ ≤ 2 * M * ((1 + Real.log (2 * M * L)) * (1 + max 1 (Real.log RT))) * RT :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsplit (by positivity)) hRT.le
    _ = (2 * M * (1 + Real.log (2 * M * L))) * (1 + max 1 (Real.log RT)) * RT := by ring
    _ ≤ (16 * (s : ℝ)) ^ (2 * (s + 3)) * (1 + max 1 (Real.log RT)) * RT :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfinal_coeff (by linarith only [hW1])) hRT.le
    _ = (1 : ℝ) * (16 * (1 : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) *
          (1 + max 1 (Real.log RT)) * RT := by ring

private lemma algebra_ge2 {d r : ℕ} (hd2 : 2 ≤ d) (hr : 1 ≤ r) {H RT : ℝ}
    (hH : 0 < H) (hRT : 0 < RT)
    (hbound :
      let s := r + 1
      let a : ℝ := (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1)
      let c : ℝ := a / 2 * (Real.log (3 * (d : ℝ))) ^ 3
      let md : ℝ := mahlerLower d
      H ≤ 2 * (s : ℝ) * (Matveev.C s * (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) *
        (Real.pi * (1 + Real.pi / md) ^ r * a)) * RT *
        (1 + Real.log ((s : ℝ) * max 1 (2 * c * H)))) :
    let s := r + 1
    H ≤ (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) *
      (1 + max 1 (Real.log RT)) * RT := by
  intro s
  set a : ℝ := (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1)
  set c : ℝ := a / 2 * (Real.log (3 * (d : ℝ))) ^ 3
  set md : ℝ := mahlerLower d
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hsR : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 2 ≤ s by omega)
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have ha1 : 1 ≤ a := one_le_a_param r
  have ha_pos : 0 < a := by linarith only [ha1]
  have hlog3d_pos : 0 < Real.log (3 * (d : ℝ)) := Real.log_pos (by linarith only [hdR])
  have hc_pos : 0 < c := by positivity
  have hmd_pos : 0 < md := mahlerLower_pos d
  have h1logd : 1 ≤ 1 + Real.log (d : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (d : ℝ) by linarith only [hdR])]
  set M : ℝ := 2 * (s : ℝ) * (3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ)) * (d : ℝ) ^ 2 *
    (1 + Real.log (d : ℝ)) * Real.pi * 2 * (15 * (1 + Real.pi / md) * (s : ℝ) ^ 2) ^ r
  have ha_ub : a ≤ 2 * ((s : ℝ) ^ 2 / 2) ^ r := a_param_le hr (by omega)
  have hCs_eq : Matveev.C s = 3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ) * (30 : ℝ) ^ r := by
    unfold Matveev.C
    rw [show s + 4 = 5 + r by omega, pow_add]
    ring
  have hM_ge_raw : 2 * (s : ℝ) * (Matveev.C s * (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) *
      (Real.pi * (1 + Real.pi / md) ^ r * a)) ≤ M := by
    rw [hCs_eq]
    have hcombine : (30 : ℝ) ^ r * (1 + Real.pi / md) ^ r * ((s : ℝ) ^ 2 / 2) ^ r =
        (15 * (1 + Real.pi / md) * (s : ℝ) ^ 2) ^ r := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring
    have h1 : 2 * (s : ℝ) * (3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ) * (30 : ℝ) ^ r *
        (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) * (Real.pi * (1 + Real.pi / md) ^ r * a)) ≤
      2 * (s : ℝ) * (3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ) * (30 : ℝ) ^ r *
        (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) *
        (Real.pi * (1 + Real.pi / md) ^ r * (2 * ((s : ℝ) ^ 2 / 2) ^ r))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left ha_ub (by positivity)
    calc _ ≤ _ := h1
      _ = 2 * (s : ℝ) * (3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ)) * (d : ℝ) ^ 2 *
            (1 + Real.log (d : ℝ)) * Real.pi * 2 *
            ((30 : ℝ) ^ r * (1 + Real.pi / md) ^ r * ((s : ℝ) ^ 2 / 2) ^ r) := by ring
      _ = M := by rw [hcombine]
  have hM_pos : 0 < M := by positivity
  have h2M : 1 ≤ 2 * M := by
    have h1 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ (5.5 : ℝ) :=
      Real.one_le_rpow (by linarith only [hsR]) (by norm_num)
    have hbase1 : (1 : ℝ) ≤ 15 * (1 + Real.pi / md) * (s : ℝ) ^ 2 := by
      have : 0 ≤ Real.pi / md := by positivity
      nlinarith only [this, hsR]
    have h2 : (1 : ℝ) ≤ (15 * (1 + Real.pi / md) * (s : ℝ) ^ 2) ^ r := one_le_pow₀ hbase1
    have h3 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
    have h4 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hp1 : (1 : ℝ) ≤ 2 * (s : ℝ) * (3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ)) := by
      have : (1 : ℝ) ≤ 3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ) := by linarith only [h1]
      nlinarith only [this, hsR]
    have hp2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) :=
      one_le_mul_of_one_le_of_one_le h3 h1logd
    have hp3 : (1 : ℝ) ≤ Real.pi * 2 * (15 * (1 + Real.pi / md) * (s : ℝ) ^ 2) ^ r := by
      have : (1 : ℝ) ≤ Real.pi * 2 := by linarith only [h4]
      exact one_le_mul_of_one_le_of_one_le this h2
    have hM1 : 1 ≤ M := by
      dsimp only [M]
      have ha := one_le_mul_of_one_le_of_one_le hp1 hp2
      have hb := one_le_mul_of_one_le_of_one_le ha hp3
      linarith only [hb]
    linarith only [hM1]
  set L : ℝ := (s : ℝ) * max 1 (2 * c)
  have hL1 : 1 ≤ L := by
    have : 1 ≤ max (1 : ℝ) (2 * c) := le_max_left _ _
    nlinarith only [this, hsR]
  have hsB_le : (s : ℝ) * max 1 (2 * c * H) ≤ L * max 1 H := by
    have hB_le : max 1 (2 * c * H) ≤ max 1 (2 * c) * max 1 H := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
      · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hH.le (by positivity)
    calc (s : ℝ) * max 1 (2 * c * H)
        ≤ (s : ℝ) * (max 1 (2 * c) * max 1 H) :=
          mul_le_mul_of_nonneg_left hB_le (by linarith only [hsR])
      _ = L * max 1 H := by dsimp only [L]; ring
  have hH_le : H ≤ M * RT * (1 + Real.log (L * max 1 H)) := by
    have h1logsB : 0 ≤ 1 + Real.log ((s : ℝ) * max 1 (2 * c * H)) := by
      have hge1 : 1 ≤ (s : ℝ) * max 1 (2 * c * H) :=
        one_le_mul_of_one_le_of_one_le (by linarith only [hsR]) (le_max_left _ _)
      linarith [Real.log_nonneg hge1]
    have hstep1 : 2 * (s : ℝ) * (Matveev.C s * (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) *
        (Real.pi * (1 + Real.pi / md) ^ r * a)) * RT *
        (1 + Real.log ((s : ℝ) * max 1 (2 * c * H))) ≤
        M * RT * (1 + Real.log ((s : ℝ) * max 1 (2 * c * H))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM_ge_raw hRT.le) h1logsB
    have hlog : Real.log ((s : ℝ) * max 1 (2 * c * H)) ≤ Real.log (L * max 1 H) :=
      Real.log_le_log (by
        have : 0 < max (1 : ℝ) (2 * c * H) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        positivity) hsB_le
    have hstep2 : M * RT * (1 + Real.log ((s : ℝ) * max 1 (2 * c * H))) ≤
        M * RT * (1 + Real.log (L * max 1 H)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlog]) (by positivity)
    exact hbound.trans (hstep1.trans hstep2)
  have habs := absorb_log hH hM_pos hL1 hRT h2M hH_le
  have hM_ub : M ≤ (2.44 / ((s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r)) *
      ((d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3))) := by
    have hbase : 15 * (1 + Real.pi / md) * (s : ℝ) ^ 2 ≤
        (1 / 3 : ℝ) * (256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
      have hfb := factor_bound_ge2 hd2
      have h1 : 15 * (1 + Real.pi / md) * (s : ℝ) ^ 2 ≤ 85 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hfb (by positivity)
      have hds : 0 ≤ (d : ℝ) ^ 2 * (s : ℝ) ^ 2 := by positivity
      linarith only [h1, hds]
    have hpowr : (15 * (1 + Real.pi / md) * (s : ℝ) ^ 2) ^ r ≤
        (1 / 3 : ℝ) ^ r * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r) := by
      calc (15 * (1 + Real.pi / md) * (s : ℝ) ^ 2) ^ r
          ≤ ((1 / 3 : ℝ) * (256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2)) ^ r :=
            pow_le_pow_left₀ (by positivity) hbase r
        _ = (1 / 3 : ℝ) ^ r * (256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2) ^ r := mul_pow _ _ r
        _ = (1 / 3 : ℝ) ^ r * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r) := by
            rw [pow_mul]
            congr 2
            ring
    have hs55 : ((s : ℝ) + 1) ^ (5.5 : ℝ) ≤ (729 / 64 : ℝ) * (s : ℝ) ^ 6 := by
      have h1 : ((s : ℝ) + 1) ^ (5.5 : ℝ) ≤ ((s : ℝ) + 1) ^ ((6 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hsR]) (by norm_num)
      rw [Real.rpow_natCast] at h1
      have h3 : ((s : ℝ) + 1) ^ 6 ≤ ((3 / 2 : ℝ) * (s : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (by linarith only [hsR]) (by linarith only [hsR]) 6
      calc ((s : ℝ) + 1) ^ (5.5 : ℝ) ≤ ((s : ℝ) + 1) ^ 6 := h1
        _ ≤ ((3 / 2 : ℝ) * (s : ℝ)) ^ 6 := h3
        _ = (729 / 64 : ℝ) * (s : ℝ) ^ 6 := by ring
    have hlogd : 1 + Real.log (d : ℝ) ≤ (d : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) by linarith only [hdR])]
    have hpi : Real.pi ≤ 3.15 := Real.pi_lt_d2.le
    have hpref : 2 * (s : ℝ) * (3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ)) * (d : ℝ) ^ 2 *
        (1 + Real.log (d : ℝ)) * Real.pi * 2 ≤
        (2.44 * 4294967296 : ℝ) * (s : ℝ) ^ 7 * (d : ℝ) ^ 3 := by
      have h1 : 2 * (s : ℝ) * (3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ)) ≤
          2 * (s : ℝ) * (3 * 30 ^ 5 * ((729 / 64 : ℝ) * (s : ℝ) ^ 6)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hs55 (by norm_num)) (by positivity)
      have h2 : (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) ≤ (d : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hlogd (show 0 ≤ (d : ℝ) ^ 2 by positivity)
        have hd3 : (d : ℝ) ^ 2 * (d : ℝ) = (d : ℝ) ^ 3 := by ring
        linarith only [this, hd3]
      have ha_m := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hb_m := mul_le_mul ha_m hpi Real.pi_pos.le (by positivity)
      have hnum : (20925489375 / 2 : ℝ) ≤ 2.44 * 4294967296 := by norm_num
      have hfinal := mul_le_mul_of_nonneg_right hnum (show 0 ≤ (s : ℝ) ^ 7 * (d : ℝ) ^ 3 by positivity)
      calc 2 * (s : ℝ) * (3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ)) * (d : ℝ) ^ 2 *
            (1 + Real.log (d : ℝ)) * Real.pi * 2
          = 2 * (s : ℝ) * (3 * 30 ^ 5 * ((s : ℝ) + 1) ^ (5.5 : ℝ)) *
            ((d : ℝ) ^ 2 * (1 + Real.log (d : ℝ))) * Real.pi * 2 := by ring
        _ ≤ (2 * (s : ℝ) * (3 * 30 ^ 5 * ((729 / 64 : ℝ) * (s : ℝ) ^ 6))) *
            (d : ℝ) ^ 3 * 3.15 * 2 := by linarith only [hb_m]
        _ = (20925489375 / 2 : ℝ) * ((s : ℝ) ^ 7 * (d : ℝ) ^ 3) := by ring
        _ ≤ (2.44 * 4294967296 : ℝ) * ((s : ℝ) ^ 7 * (d : ℝ) ^ 3) := hfinal
        _ = (2.44 * 4294967296 : ℝ) * (s : ℝ) ^ 7 * (d : ℝ) ^ 3 := by ring
    have hexp : 2 * (s + 3) = 2 * r + 8 := by omega
    rw [hexp, pow_add]
    have h8 : (16 * (d : ℝ) * (s : ℝ)) ^ 8 = 4294967296 * (d : ℝ) ^ 8 * (s : ℝ) ^ 8 := by ring
    rw [h8]
    have hM1 : M ≤ ((2.44 * 4294967296 : ℝ) * (s : ℝ) ^ 7 * (d : ℝ) ^ 3) *
        ((1 / 3 : ℝ) ^ r * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r)) :=
      mul_le_mul hpref hpowr (by positivity) (by positivity)
    have hident : ((2.44 * 4294967296 : ℝ) * (s : ℝ) ^ 7 * (d : ℝ) ^ 3) *
        ((1 / 3 : ℝ) ^ r * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r)) =
        (2.44 / ((s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r)) *
          ((d : ℝ) * ((16 * (d : ℝ) * (s : ℝ)) ^ (2 * r) *
            (4294967296 * (d : ℝ) ^ 8 * (s : ℝ) ^ 8))) := by
      rw [one_div_pow]
      have hs0 : (s : ℝ) ≠ 0 := by linarith only [hsR]
      have hd0 : (d : ℝ) ≠ 0 := by linarith only [hdR]
      have h30 : (3 : ℝ) ^ r ≠ 0 := by positivity
      field_simp [hs0, hd0, h30]
    linarith only [hM1, hident]
  have h2M_ub : 2 * M ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 8) := by
    have hexp : 2 * (s + 3) = 2 * r + 8 := by omega
    have hM_ub' : M ≤ (2.44 / ((s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r)) *
        ((d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 8)) := by rwa [hexp] at hM_ub
    have hd5 : (32 : ℝ) ≤ (d : ℝ) ^ 5 := by
      have hd2' : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
      have hd4' : (16 : ℝ) ≤ (d : ℝ) ^ 4 := by nlinarith only [hd2']
      nlinarith only [hd4', hdR]
    have h3r : (3 : ℝ) ≤ (3 : ℝ) ^ r := by
      have : (3 : ℝ) ^ 1 ≤ (3 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
      simpa using this
    have hcoeff : 2 * (2.44 / ((s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r)) * (d : ℝ) ≤ 1 := by
      have hd0 : (d : ℝ) ≠ 0 := by linarith only [hdR]
      have hs0 : (s : ℝ) ≠ 0 := by linarith only [hsR]
      have h30 : (3 : ℝ) ^ r ≠ 0 := by positivity
      have heq : 2 * (2.44 / ((s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r)) * (d : ℝ) =
          4.88 / ((s : ℝ) * (d : ℝ) ^ 5 * (3 : ℝ) ^ r) := by field_simp [hd0, hs0, h30]; norm_num
      rw [heq, div_le_one (by positivity)]
      have hsd5 : 64 ≤ (s : ℝ) * (d : ℝ) ^ 5 := by nlinarith only [hsR, hd5]
      nlinarith only [hsd5, h3r]
    have hpow_nn : 0 ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 8) := by positivity
    calc 2 * M ≤ (2 * (2.44 / ((s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r)) * (d : ℝ)) *
          (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 8) := by linarith only [hM_ub']
      _ ≤ 1 * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 8) :=
          mul_le_mul_of_nonneg_right hcoeff hpow_nn
      _ = (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 8) := one_mul _
  have hL_ub : L ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 2) := by
    have hbase_ge1 : (1 : ℝ) ≤ 16 * (d : ℝ) * (s : ℝ) := by nlinarith only [hdR, hsR]
    have h1 : (s : ℝ) * 1 ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 2) := by
      have hpow : (16 * (d : ℝ) * (s : ℝ)) ^ 1 ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 2) :=
        pow_le_pow_right₀ hbase_ge1 (by omega)
      simp only [pow_one] at hpow
      nlinarith only [hpow, hdR, hsR]
    have h2 : (s : ℝ) * (2 * c) ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 2) := by
      have hcube : (Real.log (3 * (d : ℝ))) ^ 3 ≤ 64 * (3 * (d : ℝ)) :=
        log_cube_le_linear (by linarith only [hdR])
      have h2c_eq : 2 * c = a * (Real.log (3 * (d : ℝ))) ^ 3 := by dsimp only [c]; ring
      have h2c_le : 2 * c ≤ 384 * (d : ℝ) * ((s : ℝ) ^ 2 / 2) ^ r := by
        rw [h2c_eq]
        have hmul := mul_le_mul ha_ub hcube (by positivity) (by positivity)
        calc a * (Real.log (3 * (d : ℝ))) ^ 3
            ≤ 2 * ((s : ℝ) ^ 2 / 2) ^ r * (64 * (3 * (d : ℝ))) := hmul
          _ = 384 * (d : ℝ) * ((s : ℝ) ^ 2 / 2) ^ r := by ring
      have hpow_eq : (16 * (d : ℝ) * (s : ℝ)) ^ (2 * r + 2) =
          (256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2) * (256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2) ^ r := by
        rw [pow_add, pow_mul]
        ring
      rw [hpow_eq]
      have hfront : 384 * (d : ℝ) * (s : ℝ) ≤ 256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2 := by
        have hds : 4 ≤ (d : ℝ) * (s : ℝ) := by nlinarith only [hdR, hsR]
        nlinarith only [hds, hdR, hsR]
      have htail : ((s : ℝ) ^ 2 / 2) ^ r ≤ (256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2) ^ r := by
        have hd2' : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
        have hs2' : 0 ≤ (s : ℝ) ^ 2 := by positivity
        exact pow_le_pow_left₀ (by positivity) (by nlinarith only [hd2', hs2']) r
      calc (s : ℝ) * (2 * c) ≤ (s : ℝ) * (384 * (d : ℝ) * ((s : ℝ) ^ 2 / 2) ^ r) :=
            mul_le_mul_of_nonneg_left h2c_le (by linarith only [hsR])
        _ = (384 * (d : ℝ) * (s : ℝ)) * ((s : ℝ) ^ 2 / 2) ^ r := by ring
        _ ≤ (256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2) * (256 * (d : ℝ) ^ 2 * (s : ℝ) ^ 2) ^ r :=
            mul_le_mul hfront htail (by positivity) (by positivity)
    dsimp only [L]
    rw [mul_max_of_nonneg _ _ (by linarith only [hsR])]
    exact max_le h1 h2
  have h2ML_ub : 2 * M * L ≤ (16 * (d : ℝ) * (s : ℝ)) ^ (4 * r + 10) := by
    have hexp : (2 * r + 8) + (2 * r + 2) = 4 * r + 10 := by omega
    rw [← hexp, pow_add]
    exact mul_le_mul h2M_ub hL_ub (by linarith only [hL1]) (by positivity)
  have hlog16 : Real.log (16 * (d : ℝ) * (s : ℝ)) ≤ 2.16 + (d : ℝ) / 2 + (s : ℝ) / 2 := by
    have hsplit : 16 * (d : ℝ) * (s : ℝ) = (2 : ℝ) ^ (6 : ℕ) * ((d : ℝ) / 2) * ((s : ℝ) / 2) := by
      ring
    rw [hsplit, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hlog2 := Real.log_two_lt_d9
    have hd_half : Real.log ((d : ℝ) / 2) ≤ (d : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [hdR])
    have hs_half : Real.log ((s : ℝ) / 2) ≤ (s : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [hsR])
    norm_num at hlog2 ⊢
    linarith only [hlog2, hd_half, hs_half]
  set A_log : ℝ := (4 * (r : ℝ) + 10) * (2.16 + (d : ℝ) / 2 + (s : ℝ) / 2)
  have hlog_ub : Real.log (2 * M * L) ≤ A_log := by
    have h1 : Real.log (2 * M * L) ≤ Real.log ((16 * (d : ℝ) * (s : ℝ)) ^ (4 * r + 10)) :=
      Real.log_le_log (by positivity) h2ML_ub
    rw [Real.log_pow] at h1
    have hcast : ((4 * r + 10 : ℕ) : ℝ) = 4 * (r : ℝ) + 10 := by push_cast; ring
    rw [hcast] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hlog16 (by positivity))
  have hA_log_ge1 : 1 ≤ A_log := by
    dsimp only [A_log]
    nlinarith only [hrR, hdR, hsR]
  have hW1 : 1 ≤ max (1 : ℝ) (Real.log RT) := le_max_left _ _
  have hsum_le : Real.log (2 * M * L) + max 1 (Real.log RT) ≤
      A_log * (1 + max 1 (Real.log RT)) := by nlinarith only [hlog_ub, hA_log_ge1, hW1]
  have hcoeff_final : 2 * (2.44 / ((s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r)) * A_log ≤ 1 := by
    have hden_pos : 0 < (s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r := by positivity
    have heq : 2 * (2.44 / ((s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r)) * A_log =
        (4.88 * A_log) / ((s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r) := by ring
    rw [heq, div_le_one hden_pos]
    have hs_eqR : (s : ℝ) = (r : ℝ) + 1 := by exact_mod_cast (rfl : s = r + 1)
    dsimp only [A_log]
    rw [hs_eqR]
    have hpe := poly_exp_ge2 hd2 hr
    linarith only [hpe]
  have htarget_nn : 0 ≤ (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) := by positivity
  calc H ≤ 2 * M * (Real.log (2 * M * L) + max 1 (Real.log RT)) * RT := habs
    _ ≤ 2 * M * (A_log * (1 + max 1 (Real.log RT))) * RT :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hRT.le
    _ = (2 * M * A_log) * (1 + max 1 (Real.log RT)) * RT := by ring
    _ ≤ ((2 * (2.44 / ((s : ℝ) * (d : ℝ) ^ 6 * (3 : ℝ) ^ r)) * A_log) *
          ((d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)))) *
          (1 + max 1 (Real.log RT)) * RT := by
        refine mul_le_mul_of_nonneg_right ?_ hRT.le
        refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hW1])
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_ub
          (by norm_num : (0 : ℝ) ≤ 2)) (by linarith only [hA_log_ge1] : 0 ≤ A_log)
        linarith only [h1]
    _ ≤ (1 * ((d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)))) *
          (1 + max 1 (Real.log RT)) * RT := by
        refine mul_le_mul_of_nonneg_right ?_ hRT.le
        refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hW1])
        exact mul_le_mul_of_nonneg_right hcoeff_final htarget_nn
    _ = (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) *
          (1 + max 1 (Real.log RT)) * RT := by ring

private lemma logHeight₁_ge_mahlerLower (K : Type) [Field K] [NumberField K]
    (α : K) (hα0 : α ≠ 0) (hnotroot : ¬ ∃ k : ℕ, 0 < k ∧ α ^ k = 1) :
    mahlerLower (Module.finrank ℚ K) ≤ Height.logHeight₁ α := by
  classical
  set d := Module.finrank ℚ K
  have hd_pos : 1 ≤ d := Module.finrank_pos (R := ℚ) (M := K)
  by_cases hint : IsIntegral ℤ α
  swap
  · have hsome : ∃ v : NumberField.FinitePlace K, 2 ≤ v α := by
      by_contra hall
      push Not at hall
      apply hint
      have hrange : α ∈ (algebraMap (NumberField.RingOfIntegers K) K).range :=
        IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
          (R := NumberField.RingOfIntegers K) K α fun w => by
          by_contra hgt
          push Not at hgt
          let v := NumberField.FinitePlace.mk w
          have hv_lt : v α < 2 := hall v
          have hne : w.valuation K α ≠ 0 := (w.valuation K).ne_zero_iff.mpr hα0
          have hv_eq : v α = (Ideal.absNorm w.asIdeal : ℝ) ^ (WithZero.log (w.valuation K α)) := by
            rw [NumberField.FinitePlace.mk_apply, NumberField.FinitePlace.norm_embedding',
              WithZeroMulInt.toNNReal_neg_apply
                (NumberField.HeightOneSpectrum.absNorm_ne_zero w) hne]
            simp [NNReal.coe_zpow]
          have hlog_pos : (1 : ℤ) ≤ WithZero.log (w.valuation K α) := by
            rw [← WithZero.exp_log hne, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hgt
            omega
          have hN2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by
            exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
          have hge2 : (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (WithZero.log (w.valuation K α)) := by
            calc (2 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := hN2
              _ = (Ideal.absNorm w.asIdeal : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
              _ ≤ _ := zpow_le_zpow_right₀ (by linarith) hlog_pos
          linarith
      rcases hrange with ⟨β, rfl⟩
      exact NumberField.RingOfIntegers.isIntegral_coe β
    obtain ⟨v₀, hv₀⟩ := hsome
    have hlog2_le : Real.log 2 ≤ Height.logHeight₁ α := by
      rw [NumberField.logHeight₁_eq]
      have hinf_nn : 0 ≤ ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w α) :=
        Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
      have hfin_supp : (fun v : NumberField.FinitePlace K => Real.posLog (v α)).support.Finite := by
        refine (NumberField.FinitePlace.hasFiniteMulSupport hα0).subset fun v hv => ?_
        simp only [Function.mem_support, Function.mem_mulSupport] at hv ⊢
        intro h1
        exact hv (by simp [h1, Real.posLog])
      have hv₀_le : Real.posLog (v₀ α) ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v α) :=
        single_le_finsum v₀ hfin_supp (fun _ => Real.posLog_nonneg)
      have hpl : Real.log 2 ≤ Real.posLog (v₀ α) := by
        rw [Real.posLog_def]
        exact (Real.log_le_log (by norm_num) hv₀).trans (le_max_right _ _)
      linarith
    have hm1 : mahlerLower d ≤ 0.18 := by
      have hanti := mahlerLower_anti (le_refl 1) hd_pos
      simpa [mahlerLower] using hanti
    linarith [Real.log_two_gt_d9]
  set P : Polynomial ℤ := minpoly ℤ α
  have hPmon : P.Monic := minpoly.monic hint
  have hPirr : Irreducible P := minpoly.irreducible hint
  set d' := P.natDegree
  have hα_int_Q : IsIntegral ℚ α := hint.tower_top
  have hminQ : minpoly ℚ α = P.map (algebraMap ℤ ℚ) :=
    (minpoly.eq_of_irreducible_of_monic
      ((Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
        hPmon.isPrimitive).mp hPirr)
      (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K := by ext n; simp
        rw [hcomp]
        exact minpoly.aeval ℤ α)
      (hPmon.map (algebraMap ℤ ℚ))).symm
  have hd'_dvd : d' ∣ d := by
    have hfin : Module.finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) = d' := by
      rw [IntermediateField.adjoin.finrank hα_int_Q, hminQ, hPmon.natDegree_map]
    rw [← hfin]
    exact ⟨Module.finrank (IntermediateField.adjoin ℚ ({α} : Set K)) K,
      (Module.finrank_mul_finrank ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) K).symm⟩
  have hd'_le : d' ≤ d := Nat.le_of_dvd hd_pos hd'_dvd
  have hd'_pos : 1 ≤ d' := minpoly.natDegree_pos hint
  have hM_gt1 : 1 < pmahler P := by
    by_contra hle
    push Not at hle
    have hM1 : pmahler P = 1 := le_antisymm hle (mahler_ge_one P hPmon.ne_zero)
    have hP0 : P.eval 0 ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      have hα_prod : Polynomial.eval₂ (Int.castRingHom K) α P = 0 := by
        simpa [Polynomial.aeval_def] using minpoly.aeval ℤ α
      rw [hq, map_zero, sub_zero, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hα_prod
      have hq0 := (mul_eq_zero.mp hα_prod).resolve_left hα0
      rcases hPirr.isUnit_or_isUnit (by simpa using hq) with hu | hu
      · exact not_isUnit_X_int hu
      · have hq0_deg := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hqC := Polynomial.eq_C_of_natDegree_eq_zero hq0_deg
        rw [hqC, Polynomial.eval₂_C] at hq0
        have : q.coeff 0 = 0 := by
          change ((q.coeff 0 : ℤ) : K) = 0 at hq0
          exact_mod_cast hq0
        rw [hqC, this, map_zero, mul_zero] at hq
        exact hPmon.ne_zero (by simpa using hq)
    have hroots_unit : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ∃ k : ℕ, 0 < k ∧ z ^ k = 1 :=
      ((LehmerDobrowolski.kronecker_mahler P hPmon.ne_zero hP0).mp hM1).2
    let σ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom
    have hσ_mem : σ α ∈ (P.map (Int.castRingHom ℂ)).roots := by
      rw [Polynomial.mem_roots (hPmon.map _).ne_zero, Polynomial.IsRoot.def, Polynomial.eval_map]
      have h1 := congrArg σ (minpoly.aeval ℤ α)
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h1
      have hcomp : σ.comp (algebraMap ℤ K) = Int.castRingHom ℂ := RingHom.ext_int _ _
      rwa [hcomp] at h1
    obtain ⟨k, hk, hzk⟩ := hroots_unit (σ α) hσ_mem
    apply hnotroot
    refine ⟨k, hk, ?_⟩
    have hσ_pow : σ (α ^ k) = σ 1 := by rw [map_pow, map_one]; exact hzk
    exact σ.injective hσ_pow
  have hroot_surj : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ∃ σ : K →+* ℂ, σ α = z := by
    intro z hz
    have hz0 : (P.map (Int.castRingHom ℂ)).eval z = 0 :=
      Polynomial.IsRoot.def.mp ((Polynomial.mem_roots (hPmon.map _).ne_zero).mp hz)
    have hmin_z : Polynomial.aeval z (minpoly ℚ α) = 0 := by
      rw [hminQ, Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := by ext n; simp
      rw [hcomp]
      simpa [Polynomial.eval_map] using hz0
    let eQ : IntermediateField.adjoin ℚ ({α} : Set K) ≃ₐ[ℚ] AdjoinRoot (minpoly ℚ α) :=
      (IntermediateField.adjoinRootEquivAdjoin ℚ hα_int_Q).symm
    let φ0 : AdjoinRoot (minpoly ℚ α) →ₐ[ℚ] ℂ :=
      AdjoinRoot.liftAlgHom (minpoly ℚ α) (Algebra.ofId ℚ ℂ) z hmin_z
    let φ : IntermediateField.adjoin ℚ ({α} : Set K) →ₐ[ℚ] ℂ := φ0.comp eQ.toAlgHom
    let _ : Algebra (IntermediateField.adjoin ℚ ({α} : Set K)) ℂ := φ.toRingHom.toAlgebra
    let σ : K →ₐ[IntermediateField.adjoin ℚ ({α} : Set K)] ℂ := IsAlgClosed.lift
    refine ⟨σ.toRingHom, ?_⟩
    have hcomm := σ.commutes ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩
    have h1 : φ ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩ = z := by
      have heq_root : eQ ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩ =
          AdjoinRoot.root (minpoly ℚ α) := by
        rw [show (⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩ : _) =
          IntermediateField.AdjoinSimple.gen ℚ α from rfl]
        exact IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen ℚ hα_int_Q
      change φ0 (eQ ⟨α, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton α)⟩) = z
      rw [heq_root]
      dsimp only [φ0]
      exact AdjoinRoot.liftAlgHom_root _ _ _ _
    exact hcomm.trans h1
  have hH_ge_M : Real.log (pmahler P) ≤ Height.logHeight₁ α := by
    have hsum_emb : ∑ σ : K →+* ℂ, Real.posLog ‖σ α‖ =
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.posLog (w α) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := NumberField.InfinitePlace.mk)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcard :
          (Finset.univ.filter (fun σ : K →+* ℂ => NumberField.InfinitePlace.mk σ = w)).card =
            w.mult :=
        NumberField.InfinitePlace.card_filter_mk_eq w
      calc ∑ σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => NumberField.InfinitePlace.mk σ = w),
            Real.posLog ‖σ α‖
          = ∑ _σ ∈ Finset.univ.filter (fun σ : K →+* ℂ => NumberField.InfinitePlace.mk σ = w),
              Real.posLog (w α) :=
            Finset.sum_congr rfl fun σ hσ => by rw [← (Finset.mem_filter.mp hσ).2]; rfl
        _ = (w.mult : ℝ) * Real.posLog (w α) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hlogM_eq : Real.log (pmahler P) =
        ∑ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖z‖ := by
      have hnod := monic_irreducible_roots_nodup P hPmon hPirr
      unfold pmahler LehmerDobrowolski.mahler
      rw [hPmon.leadingCoeff, Int.cast_one, norm_one, one_mul,
        show ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod =
          ∏ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, max (1 : ℝ) ‖z‖ by
            rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
              Multiset.dedup_eq_self.mpr hnod],
        Real.log_prod (fun z _ => (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne')]
      exact Finset.sum_congr rfl fun z _ => (Real.posLog_eq_log_max_one (norm_nonneg z)).symm
    have hsurj_le : ∑ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖z‖ ≤
        ∑ σ : K →+* ℂ, Real.posLog ‖σ α‖ := by
      have hpick : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots.toFinset, ∃ σ : K →+* ℂ, σ α = z :=
        fun z hz => hroot_surj z (Multiset.mem_toFinset.mp hz)
      choose σof hσof using fun z : (P.map (Int.castRingHom ℂ)).roots.toFinset => hpick z.1 z.2
      rw [← Finset.sum_coe_sort ((P.map (Int.castRingHom ℂ)).roots.toFinset)]
      calc ∑ z : (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖z.1‖
          = ∑ z : (P.map (Int.castRingHom ℂ)).roots.toFinset, Real.posLog ‖σof z α‖ :=
            Finset.sum_congr rfl fun z _ => by rw [hσof z]
        _ ≤ ∑ σ ∈ Finset.univ.image σof, Real.posLog ‖σ α‖ := by
            rw [Finset.sum_image (fun z₁ _ z₂ _ h =>
              Subtype.ext (by rw [← hσof z₁, ← hσof z₂, h]))]
        _ ≤ ∑ σ : K →+* ℂ, Real.posLog ‖σ α‖ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Real.posLog_nonneg
    rw [NumberField.logHeight₁_eq]
    have hfin_nn : 0 ≤ ∑ᶠ v : NumberField.FinitePlace K, Real.posLog (v α) :=
      finsum_nonneg fun _ => Real.posLog_nonneg
    linarith [hlogM_eq, hsurj_le, hsum_emb]
  exact (mahlerLower_anti hd'_pos hd'_le).trans
    ((log_mahler_ge_mahlerLower d' P rfl hPmon hPirr hd'_pos hM_gt1).trans hH_ge_M)

private lemma norm_complex_log_le {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) (α : K) :
    ‖Complex.log (σ α)‖ ≤ Height.logHeight₁ α + Real.pi := by
  have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log (σ α))
  rw [Complex.log_re, Complex.log_im] at h1
  have h2 : |Real.log ‖σ α‖| ≤ Height.logHeight₁ α :=
    abs_le.mpr ⟨Matveev.neg_logHeight₁_le_log_norm σ α, Matveev.log_norm_le_logHeight₁ σ α⟩
  have h3 : |(σ α).arg| ≤ Real.pi := Complex.abs_arg_le_pi (σ α)
  linarith

private lemma root_of_unity_bounds {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {z : K} {k : ℕ} (hk : 0 < k) (hzk : z ^ k = 1) :
    z ≠ 0 ∧ Height.logHeight₁ z = 0 ∧ ‖Complex.log (σ z)‖ ≤ Real.pi := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow hk.ne'] at hzk
    exact zero_ne_one hzk
  have hzh : Height.logHeight₁ z = 0 := by
    have h := Height.logHeight₁_pow z k
    rw [hzk, Height.logHeight₁_one] at h
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    exact (mul_eq_zero.mp h.symm).resolve_left hk0
  have hzlog : ‖Complex.log (σ z)‖ ≤ Real.pi := by
    have h := norm_complex_log_le σ z
    rw [hzh, zero_add] at h
    exact h
  exact ⟨hz0, hzh, hzlog⟩

private lemma non_torsion_of_indep {K : Type} [Field K] {r : ℕ} {u : Fin r → K}
    (hind : ∀ t : Fin r → ℤ, (∏ i, (u i) ^ (t i)) = 1 → t = 0) (i : Fin r) :
    ¬ ∃ k : ℕ, 0 < k ∧ (u i) ^ k = 1 := by
  classical
  rintro ⟨k, hk, hpow⟩
  let t : Fin r → ℤ := fun j => if j = i then (k : ℤ) else 0
  have hprod : ∏ j, (u j) ^ (t j) = 1 := by
    rw [Finset.prod_eq_single i]
    · simp only [t, ↓reduceIte, zpow_natCast, hpow]
    · intro j _ hji
      simp [t, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have ht0 := hind t hprod
  have hti : t i = 0 := congrFun ht0 i
  simp only [t, ↓reduceIte] at hti
  omega

private lemma log_norm_sub_one_le {K : Type} [Field K] [NumberField K]
    {s : ℕ} (hs : 2 ≤ s) {x y : K} (hxy : x + y = 1) (hhx : 0 < Height.logHeight₁ x)
    {v : NumberField.InfinitePlace K}
    (hv : Height.logHeight₁ x ≤ -(s : ℝ) * (v.mult : ℝ) * Real.log (v x)) :
    Real.log ‖v.embedding y - 1‖ ≤ -Height.logHeight₁ x / (2 * (s : ℝ)) := by
  have hsub : v.embedding y - 1 = -(v.embedding x) := by
    have h1 : v.embedding x + v.embedding y = 1 := by
      rw [← map_add, hxy, map_one]
    linear_combination h1
  have hnorm : ‖v.embedding y - 1‖ = v x := by
    rw [hsub, norm_neg, v.norm_embedding_eq]
  rw [hnorm]
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hmult_le : (v.mult : ℝ) ≤ 2 := by
    unfold NumberField.InfinitePlace.mult
    split_ifs <;> norm_num
  have hmult_pos : (0 : ℝ) < (v.mult : ℝ) := by
    unfold NumberField.InfinitePlace.mult
    split_ifs <;> norm_num
  have hlog_neg : Real.log (v x) < 0 := by
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ (s : ℝ) * (v.mult : ℝ) * Real.log (v x) := by positivity
    linarith
  have hbound : Height.logHeight₁ x ≤ -(2 * (s : ℝ)) * Real.log (v x) := by nlinarith
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma main_d1 {K : Type} [Field K] [NumberField K]
    {r : ℕ} (hr : 1 ≤ r) (hd1 : Module.finrank ℚ K = 1)
    {RT : ℝ} {x y : K} (hxy : x + y = 1) (hx0 : x ≠ 0)
    (hhyx : Height.logHeight₁ y ≤ Height.logHeight₁ x) (hhx : 0 < Height.logHeight₁ x)
    {u : Fin r → K} {b : Fin r → ℤ} {z : K}
    (hu0 : ∀ i, u i ≠ 0)
    (hu_ind : ∀ t : Fin r → ℤ, (∏ i, (u i) ^ (t i)) = 1 → t = 0)
    (hprod_h : (∏ i, Height.logHeight₁ (u i)) ≤
      (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1) * RT)
    (hz : ∃ k : ℕ, 0 < k ∧ z ^ k = 1)
    (hy_eq : y = z * ∏ i, (u i) ^ (b i))
    (hb_bd : ∀ i, |(b i : ℝ)| ≤
      2 * ((r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1) / Real.log 2) * Height.logHeight₁ y)
    {v : NumberField.InfinitePlace K}
    (hv : Height.logHeight₁ x ≤ -((r + 1 : ℕ) : ℝ) * (v.mult : ℝ) * Real.log (v x)) :
    Height.logHeight₁ x ≤
      (1 : ℝ) * (16 * (1 : ℝ) * ((r + 1 : ℕ) : ℝ)) ^ (2 * ((r + 1) + 3)) *
        (1 + max 1 (Real.log RT)) * RT := by
  classical
  let s := r + 1
  set a : ℝ := (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1)
  have ha1 : 1 ≤ a := one_le_a_param r
  have ha_pos : 0 < a := by linarith
  set c : ℝ := a / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := div_pos ha_pos hlog2_pos
  have hu_lb : ∀ i : Fin r, Real.log 2 ≤ Height.logHeight₁ (u i) := by
    intro i
    have hlb := UnitReducedCoordinates.logHeight₁_lower_bound K ∅ (u i) (hu0 i)
      (non_torsion_of_indep hu_ind i)
    dsimp only at hlb
    rwa [ite_eq_left hd1] at hlb
  have hprod_pos : 0 < ∏ i : Fin r, Height.logHeight₁ (u i) :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le hlog2_pos (hu_lb i)
  have hRT_pos : 0 < RT := by nlinarith
  let σ : K →+* ℂ := v.embedding
  have hσr : ∀ w : K, (σ w).im = 0 := by
    have hspan_dim : Module.finrank ℚ (Submodule.span ℚ ({(1 : K)} : Set K)) = 1 :=
      finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)
    have htop : Submodule.span ℚ ({(1 : K)} : Set K) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hspan_dim, hd1])
    intro w
    have hw : w ∈ Submodule.span ℚ ({(1 : K)} : Set K) := by rw [htop]; trivial
    rcases Submodule.mem_span_singleton.mp hw with ⟨q, rfl⟩
    have hq : q • (1 : K) = algebraMap ℚ K q := by
      rw [Algebra.smul_def, mul_one]
    rw [hq]
    have hcomp : σ (algebraMap ℚ K q) = (q : ℂ) := map_ratCast σ q
    rw [hcomp]
    simp
  let σR : K →+* ℝ :=
    { toFun := fun w => (σ w).re
      map_one' := by simp
      map_mul' := fun w₁ w₂ => by simp [Complex.mul_re, hσr]
      map_zero' := by simp
      map_add' := fun w₁ w₂ => by simp }
  have hσ_eq : ∀ w : K, σ w = ((σR w : ℝ) : ℂ) := fun w =>
    Complex.ext (by simp [σR]) (by simp [σR, hσr])
  have hσR0 : ∀ i : Fin r, σR (u i) ≠ 0 := fun i h =>
    hu0 i (σ.injective (by rw [hσ_eq, h, map_zero]; simp))
  let u' : Fin r → K := fun i => if 0 < σR (u i) then u i else -u i
  have hu'pos : ∀ i : Fin r, 0 < σR (u' i) := by
    intro i
    dsimp only [u']
    split_ifs with h
    · exact h
    · rw [map_neg]
      exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) (hσR0 i))
  have hu'h : ∀ i : Fin r, Height.logHeight₁ (u' i) = Height.logHeight₁ (u i) := by
    intro i
    dsimp only [u']
    split_ifs
    · rfl
    · exact Height.logHeight₁_neg _
  obtain ⟨k, hk, hzk⟩ := hz
  have hz_abs : |σR z| = 1 := by
    have hpow : |σR z| ^ k = 1 := by
      rw [← abs_pow, ← map_pow, hzk, map_one, abs_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpow.not_lt (pow_lt_one₀ (abs_nonneg _) hlt hk.ne')
    · exact hpow.not_gt (one_lt_pow₀ hgt hk.ne')
  have hy_abs : |σR y| = σR (∏ i : Fin r, (u' i) ^ (b i)) := by
    rw [hy_eq, map_mul, abs_mul, hz_abs, one_mul, map_prod, map_prod, Finset.abs_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, map_zpow₀, abs_zpow]
    congr 1
    dsimp only [u']
    split_ifs with h
    · exact abs_of_pos h
    · rw [map_neg, abs_of_nonpos (not_lt.mp h)]
  have hlog_bd := log_norm_sub_one_le (show 2 ≤ s by omega) hxy hhx hv
  have hnorm_eq : ‖σ y - 1‖ = |σR y - 1| := by
    rw [hσ_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq] at hlog_bd
  have hy_pos : 0 < σR y := by
    by_contra hle
    push Not at hle
    have hge1 : 1 ≤ |σR y - 1| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hlog0 : 0 ≤ Real.log |σR y - 1| := Real.log_nonneg hge1
    have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hneg : -Height.logHeight₁ x / (2 * (s : ℝ)) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr hhx) (by linarith)
    linarith
  have hy_prod : y = ∏ i : Fin r, (u' i) ^ (b i) := by
    apply σR.injective
    rw [← hy_abs, abs_of_pos hy_pos]
  have hy_ne1 : ∏ i : Fin r, (u' i) ^ (b i) ≠ 1 := by
    rw [← hy_prod]
    intro h1
    rw [h1] at hxy
    exact hx0 (by linear_combination hxy)
  let B : ℝ := max 1 (2 * c * Height.logHeight₁ x)
  have hA' : ∀ i : Fin r,
      Height.logHeight₁ (u' i) ≤ Height.logHeight₁ (u i) ∧
        |Real.log (σR (u' i))| ≤ Height.logHeight₁ (u i) ∧
        0.16 ≤ Height.logHeight₁ (u i) := by
    intro i
    refine ⟨(hu'h i).le, ?_, ?_⟩
    · have hnorm_u' : ‖σ (u' i)‖ = σR (u' i) := by
        rw [hσ_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hu'pos i)]
      rw [← hnorm_u', ← hu'h i]
      exact abs_le.mpr
        ⟨Matveev.neg_logHeight₁_le_log_norm σ (u' i), Matveev.log_norm_le_logHeight₁ σ (u' i)⟩
    · linarith [hu_lb i, Real.log_two_gt_d9]
  have hB' : ∀ i : Fin r, (|b i| : ℝ) ≤ B := by
    intro i
    have h1 : |(b i : ℝ)| ≤ 2 * c * Height.logHeight₁ y := hb_bd i
    have h2 : 2 * c * Height.logHeight₁ y ≤ 2 * c * Height.logHeight₁ x :=
      mul_le_mul_of_nonneg_left hhyx (by positivity)
    have h3 : |(b i : ℝ)| ≤ B := h1.trans (h2.trans (le_max_right 1 _))
    simpa [Int.cast_abs] using h3
  have hmat := Matveev.matveev_real σR (by omega : 0 < r) u' hu'pos b
    (fun i => Height.logHeight₁ (u i)) hA' B hB' hy_ne1
  dsimp only at hmat
  rw [← hy_prod, hd1, Nat.cast_one, one_pow, mul_one, Real.log_one, add_zero, mul_one] at hmat
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hCR_pos : 0 < Matveev.CReal r := by
    unfold Matveev.CReal
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    positivity
  have hB1 : 1 ≤ B := le_max_left _ _
  have h1logB : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB1]
  have hH_raw : Height.logHeight₁ x ≤ 2 * (s : ℝ) * Matveev.CReal r * a * RT * (1 + Real.log B) := by
    rw [neg_div] at hlog_bd
    have h1 : Height.logHeight₁ x / (2 * (s : ℝ)) <
        Matveev.CReal r * (1 + Real.log B) * ∏ i : Fin r, Height.logHeight₁ (u i) := by
      linarith
    have h2 : Height.logHeight₁ x < 2 * (s : ℝ) *
        (Matveev.CReal r * (1 + Real.log B) * ∏ i : Fin r, Height.logHeight₁ (u i)) := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (s : ℝ))).mp h1
      linarith
    have h3 : 2 * (s : ℝ) * (Matveev.CReal r * (1 + Real.log B) *
        ∏ i : Fin r, Height.logHeight₁ (u i)) ≤
        2 * (s : ℝ) * (Matveev.CReal r * (1 + Real.log B) * (a * RT)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hprod_h (by positivity)) (by positivity)
    linarith
  exact algebra_d1 hr hhx hRT_pos hH_raw

private lemma main_ge2 {K : Type} [Field K] [NumberField K]
    {r : ℕ} (hr : 1 ≤ r) (hd2 : 2 ≤ Module.finrank ℚ K)
    {RT : ℝ} {x y : K} (hxy : x + y = 1) (hx0 : x ≠ 0)
    (hhyx : Height.logHeight₁ y ≤ Height.logHeight₁ x) (hhx : 0 < Height.logHeight₁ x)
    {u : Fin r → K} {b : Fin r → ℤ} {z : K}
    (hu0 : ∀ i, u i ≠ 0)
    (hu_ind : ∀ t : Fin r → ℤ, (∏ i, (u i) ^ (t i)) = 1 → t = 0)
    (hprod_h : (∏ i, Height.logHeight₁ (u i)) ≤
      (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1) * RT)
    (hz : ∃ k : ℕ, 0 < k ∧ z ^ k = 1)
    (hy_eq : y = z * ∏ i, (u i) ^ (b i))
    (hb_bd : ∀ i, |(b i : ℝ)| ≤
      2 * ((r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1) / 2 *
        (Real.log (3 * (Module.finrank ℚ K : ℝ))) ^ 3) * Height.logHeight₁ y)
    {v : NumberField.InfinitePlace K}
    (hv : Height.logHeight₁ x ≤ -((r + 1 : ℕ) : ℝ) * (v.mult : ℝ) * Real.log (v x)) :
    Height.logHeight₁ x ≤
      (Module.finrank ℚ K : ℝ) *
        (16 * (Module.finrank ℚ K : ℝ) * ((r + 1 : ℕ) : ℝ)) ^ (2 * ((r + 1) + 3)) *
        (1 + max 1 (Real.log RT)) * RT := by
  classical
  let d := Module.finrank ℚ K
  let s := r + 1
  set a : ℝ := (r.factorial : ℝ) ^ 2 / (2 : ℝ) ^ (r - 1)
  have ha1 : 1 ≤ a := one_le_a_param r
  have ha_pos : 0 < a := by linarith
  set c : ℝ := a / 2 * (Real.log (3 * (d : ℝ))) ^ 3
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hlog3d_pos : 0 < Real.log (3 * (d : ℝ)) := Real.log_pos (by linarith)
  have hc_pos : 0 < c := by positivity
  set md : ℝ := mahlerLower d
  have hmd_pos : 0 < md := mahlerLower_pos d
  have hu_lb : ∀ i : Fin r, md ≤ Height.logHeight₁ (u i) := fun i =>
    logHeight₁_ge_mahlerLower K (u i) (hu0 i) (non_torsion_of_indep hu_ind i)
  have hprod_pos : 0 < ∏ i : Fin r, Height.logHeight₁ (u i) :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le hmd_pos (hu_lb i)
  have hRT_pos : 0 < RT := by nlinarith
  let σ : K →+* ℂ := v.embedding
  obtain ⟨k, hk, hzk⟩ := hz
  obtain ⟨hz0, hzh, hzlog⟩ := root_of_unity_bounds σ hk hzk
  let B : ℝ := max 1 (2 * c * Height.logHeight₁ x)
  let α : Fin (r + 1) → K := Fin.cons z u
  let b' : Fin (r + 1) → ℤ := Fin.cons 1 b
  let A : Fin (r + 1) → ℝ := Fin.cons Real.pi (fun i => Height.logHeight₁ (u i) + Real.pi)
  have hα0 : ∀ j : Fin (r + 1), α j ≠ 0 := by
    intro j
    refine Fin.cases ?_ ?_ j
    · exact hz0
    · intro i; exact hu0 i
  have hA : ∀ j : Fin (r + 1),
      Height.logHeight₁ (α j) ≤ A j ∧ ‖Complex.log (σ (α j))‖ ≤ A j ∧ 0.16 ≤ A j := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simp only [α, A, Fin.cons_zero]
      refine ⟨?_, hzlog, ?_⟩
      · rw [hzh]; exact Real.pi_pos.le
      · linarith [Real.pi_gt_three]
    · intro i
      simp only [α, A, Fin.cons_succ]
      refine ⟨?_, norm_complex_log_le σ (u i), ?_⟩
      · linarith [Real.pi_pos]
      · linarith [Height.zero_le_logHeight₁ (u i), Real.pi_gt_three]
  have hB : ∀ j : Fin (r + 1), (|b' j| : ℝ) ≤ B := by
    intro j
    refine Fin.cases ?_ ?_ j
    · simp only [b', Fin.cons_zero, abs_one, Int.cast_one]
      exact le_max_left 1 _
    · intro i
      simp only [b', Fin.cons_succ]
      have h1 : |(b i : ℝ)| ≤ 2 * c * Height.logHeight₁ y := hb_bd i
      have h2 : 2 * c * Height.logHeight₁ y ≤ 2 * c * Height.logHeight₁ x :=
        mul_le_mul_of_nonneg_left hhyx (by positivity)
      have h3 : |(b i : ℝ)| ≤ B := h1.trans (h2.trans (le_max_right 1 _))
      simpa [Int.cast_abs] using h3
  have hprod_y : ∏ j : Fin (r + 1), α j ^ b' j = y := by
    rw [Fin.prod_univ_succ]
    simp only [α, b', Fin.cons_zero, Fin.cons_succ, zpow_one]
    exact hy_eq.symm
  have hΛ : ∏ j : Fin (r + 1), α j ^ b' j ≠ 1 := by
    rw [hprod_y]
    intro h1
    rw [h1] at hxy
    exact hx0 (by linear_combination hxy)
  have hmat := Matveev.matveev σ (Nat.succ_pos r) α hα0 b' A hA B hB hΛ
  dsimp only at hmat
  rw [hprod_y] at hmat
  have hlog_bd := log_norm_sub_one_le (show 2 ≤ s by omega) hxy hhx hv
  have hprodA : ∏ j : Fin (r + 1), A j ≤
      Real.pi * (1 + Real.pi / md) ^ r * a * RT := by
    rw [Fin.prod_univ_succ]
    simp only [A, Fin.cons_zero, Fin.cons_succ]
    have hterm : ∀ i : Fin r,
        Height.logHeight₁ (u i) + Real.pi ≤ (1 + Real.pi / md) * Height.logHeight₁ (u i) := by
      intro i
      have hi : md ≤ Height.logHeight₁ (u i) := hu_lb i
      have h1 : Real.pi ≤ Real.pi / md * Height.logHeight₁ (u i) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hmd_pos]
        exact mul_le_mul_of_nonneg_left hi Real.pi_pos.le
      linarith
    have hprod_le : ∏ i : Fin r, (Height.logHeight₁ (u i) + Real.pi) ≤
        ∏ i : Fin r, ((1 + Real.pi / md) * Height.logHeight₁ (u i)) :=
      Finset.prod_le_prod₀
        (fun i _ => by linarith [Height.zero_le_logHeight₁ (u i), Real.pi_pos])
        (fun i _ => hterm i)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
    have hfac_nn : 0 ≤ (1 + Real.pi / md) ^ r := by positivity
    calc Real.pi * ∏ i : Fin r, (Height.logHeight₁ (u i) + Real.pi)
        ≤ Real.pi * ((1 + Real.pi / md) ^ r * ∏ i : Fin r, Height.logHeight₁ (u i)) :=
          mul_le_mul_of_nonneg_left hprod_le Real.pi_pos.le
      _ ≤ Real.pi * ((1 + Real.pi / md) ^ r * (a * RT)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_h hfac_nn) Real.pi_pos.le
      _ = Real.pi * (1 + Real.pi / md) ^ r * a * RT := by ring
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have h1logd : 0 < 1 + Real.log (d : ℝ) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (d : ℝ) by linarith)]
  have h1logsB : 0 ≤ 1 + Real.log ((s : ℝ) * B) := by
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
    have hge1 : 1 ≤ (s : ℝ) * B := one_le_mul_of_one_le_of_one_le hs1 (le_max_left _ _)
    linarith [Real.log_nonneg hge1]
  have hCs_pos : 0 < Matveev.C s := by
    unfold Matveev.C
    positivity
  have hH_raw : Height.logHeight₁ x ≤
      2 * (s : ℝ) * (Matveev.C s * (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) *
        (Real.pi * (1 + Real.pi / md) ^ r * a)) * RT * (1 + Real.log ((s : ℝ) * B)) := by
    rw [neg_div] at hlog_bd
    have h1 : Height.logHeight₁ x / (2 * (s : ℝ)) <
        Matveev.C s * (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) *
          (1 + Real.log ((s : ℝ) * B)) * ∏ j : Fin (r + 1), A j := by
      linarith
    have h2 : Height.logHeight₁ x < 2 * (s : ℝ) *
        (Matveev.C s * (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) *
          (1 + Real.log ((s : ℝ) * B)) * ∏ j : Fin (r + 1), A j) := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (s : ℝ))).mp h1
      linarith
    have h3 : 2 * (s : ℝ) * (Matveev.C s * (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) *
        (1 + Real.log ((s : ℝ) * B)) * ∏ j : Fin (r + 1), A j) ≤
        2 * (s : ℝ) * (Matveev.C s * (d : ℝ) ^ 2 * (1 + Real.log (d : ℝ)) *
          (1 + Real.log ((s : ℝ) * B)) * (Real.pi * (1 + Real.pi / md) ^ r * a * RT)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hprodA (by positivity)) (by positivity)
    linarith
  exact algebra_ge2 hd2 hr hhx hRT_pos hH_raw

private lemma main_of_s {K : Type} [Field K] [NumberField K]
    {s : ℕ} (hs : 2 ≤ s) {RT : ℝ} {x y : K} (hxy : x + y = 1) (hx0 : x ≠ 0)
    (hhyx : Height.logHeight₁ y ≤ Height.logHeight₁ x) (hhx : 0 < Height.logHeight₁ x)
    {u : Fin (s - 1) → K} {b : Fin (s - 1) → ℤ} {z : K}
    (hu0 : ∀ i, u i ≠ 0)
    (hu_ind : ∀ t : Fin (s - 1) → ℤ, (∏ i, (u i) ^ (t i)) = 1 → t = 0)
    (hprod_h : (∏ i, Height.logHeight₁ (u i)) ≤
      ((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2) * RT)
    (hz : ∃ k : ℕ, 0 < k ∧ z ^ k = 1)
    (hy_eq : y = z * ∏ i, (u i) ^ (b i))
    (hb_bd : ∀ i, |(b i : ℝ)| ≤
      2 * (if Module.finrank ℚ K = 1
        then ((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2) / Real.log 2
        else ((s - 1).factorial : ℝ) ^ 2 / (2 : ℝ) ^ (s - 2) / 2 *
          (Real.log (3 * (Module.finrank ℚ K : ℝ))) ^ 3) * Height.logHeight₁ y)
    {v : NumberField.InfinitePlace K}
    (hv : Height.logHeight₁ x ≤ -(s : ℝ) * (v.mult : ℝ) * Real.log (v x)) :
    Height.logHeight₁ x ≤
      (Module.finrank ℚ K : ℝ) *
        (16 * (Module.finrank ℚ K : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) *
        (1 + max 1 (Real.log RT)) * RT := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  have hr : 1 ≤ r := by omega
  have hr2 : r + 1 - 2 = r - 1 := by omega
  rw [hr2] at hprod_h hb_bd
  by_cases hd1 : Module.finrank ℚ K = 1
  · simp only [hd1, ↓reduceIte] at hb_bd
    have hres := main_d1 hr hd1 hxy hx0 hhyx hhx hu0 hu_ind hprod_h hz hy_eq hb_bd hv
    simpa [hd1] using hres
  · have hd2 : 2 ≤ Module.finrank ℚ K := by
      have := Module.finrank_pos (R := ℚ) (M := K)
      omega
    simp only [hd1, ↓reduceIte] at hb_bd
    exact main_ge2 hr hd2 hxy hx0 hhyx hhx hu0 hu_ind hprod_h hz hy_eq hb_bd hv

end UnitArchimedeanLogBoundAux

theorem Conjectures.CenterManuscripts.UnitArchimedeanLogBound : (by
  classical
  exact let N := fun {K : Type} [Field K] [NumberField K] (v : NumberField.FinitePlace K) => Ideal.absNorm v.maximalIdeal.asIdeal; let R := fun {K : Type} [Field K] [NumberField K] (T : Finset (NumberField.FinitePlace K)) => let G := Subgroup.closure {c : ClassGroup (NumberField.RingOfIntegers K) | ∃ v ∈ T, ∃ I : nonZeroDivisors (Ideal (NumberField.RingOfIntegers K)), I.val = v.maximalIdeal.asIdeal ∧ ClassGroup.mk0 I = c}; (Nat.card G : ℝ) * NumberField.Units.regulator K * ∏ v ∈ T, Real.log (N v : ℝ); let C := fun (d s p : ℕ) (u : ℝ) => (d : ℝ)*(16*d*s)^(2*(s+3))*p*(1+max 1 (Real.log u)/max 1 (Real.log p))*u; ∀ (K : Type) [Field K] [NumberField K], ∀ T : Finset (NumberField.FinitePlace K), let s := Nat.card (NumberField.InfinitePlace K) + T.card; let p := max 1 (T.sup (fun v => N v)); let d := Module.finrank ℚ K; let U := fun z : K => z ≠ 0 ∧ ∀ v : NumberField.FinitePlace K, v ∉ T → v z = 1; let a := ((s-1).factorial : ℝ)^2 / (2:ℝ)^(s-2); let c := if d = 1 then a / Real.log 2 else a / 2 * (Real.log (3*(d:ℝ)))^3; let E := fun y : K => ∃ (u : Fin (s-1) → K) (b : Fin (s-1) → ℤ) (z : K), (∀ i, U (u i)) ∧ (∀ t : Fin (s-1) → ℤ, (∏ i, (u i)^(t i)) = 1 → t = 0) ∧ (∏ i, Height.logHeight₁ (u i)) ≤ a * R T ∧ (∃ k : ℕ, 0 < k ∧ z^k = 1) ∧ y = z * ∏ i, (u i)^(b i) ∧ ∀ i, |(b i : ℝ)| ≤ 2*c*Height.logHeight₁ y; ∀ x y : K, x+y = 1 → U x → U y → Height.logHeight₁ y ≤ Height.logHeight₁ x → 0 < Height.logHeight₁ x → 2 ≤ s → E y → (∃ v : NumberField.InfinitePlace K, Height.logHeight₁ x ≤ -(s : ℝ) * v.mult * Real.log (v x)) → Height.logHeight₁ x ≤ C d s p (R T)) := by
  classical
  intro N R C K _ _ T s p d U a c E x y hxy hUx hUy hhyx hhx hs hEy hv
  obtain ⟨u, b, z, huU, hu_ind, hprod_h, hz, hy_eq, hb_bd⟩ := hEy
  obtain ⟨v, hv_bd⟩ := hv
  have hu0 : ∀ i, u i ≠ 0 := fun i => (huU i).1
  have hp1 : 1 ≤ p := le_max_left 1 _
  have hcore := UnitArchimedeanLogBoundAux.main_of_s hs hxy hUx.1 hhyx hhx hu0 hu_ind
    hprod_h hz hy_eq hb_bd hv_bd
  have hRT_nn : 0 ≤ R T := by
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (by
      have hs2 : s - 2 = (s - 1) - 1 := by omega
      dsimp only [a]
      rw [hs2]
      exact UnitArchimedeanLogBoundAux.one_le_a_param (s - 1))
    have hprod_nn : 0 ≤ ∏ i : Fin (s - 1), Height.logHeight₁ (u i) :=
      Finset.prod_nonneg fun i _ => Height.zero_le_logHeight₁ (u i)
    nlinarith
  have hp_fac := UnitArchimedeanLogBoundAux.p_mul_one_add_div_ge hp1
    (le_trans zero_le_one (le_max_left 1 (Real.log (R T))))
  have hfront_nn : 0 ≤ (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) := by positivity
  calc Height.logHeight₁ x
      ≤ (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) *
          (1 + max 1 (Real.log (R T))) * R T := hcore
    _ ≤ (d : ℝ) * (16 * (d : ℝ) * (s : ℝ)) ^ (2 * (s + 3)) *
          ((p : ℝ) * (1 + max 1 (Real.log (R T)) / max 1 (Real.log (p : ℝ)))) * R T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_fac hfront_nn) hRT_nn
    _ = C d s p (R T) := by
        dsimp only [C]
        ring
