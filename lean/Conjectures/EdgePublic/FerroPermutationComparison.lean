import Conjectures.EdgePublic.FerroPermutationComparison.SmoothingWalk

namespace FerroPermCmp

open Finset BigOperators

section ElementaryBounds

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have hcos : Real.cos θ = Real.cos (2 * (θ / 2)) := by congr 1; ring
    rw [hcos, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith

private lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h123 := (h1.add h2).sub h3
    convert h123 using 1
    norm_num
  have hf_mono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (hf_deriv t).differentiableAt
    · intro t
      rw [(hf_deriv t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0 : f 0 ≤ f x := hf_mono hx
  dsimp only [f] at h0
  simp only [neg_zero, Real.exp_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero,
    sub_self] at h0
  linarith

private lemma two_le_rpow_seven_thirteenths {R : ℝ} (hR : 4 ≤ R) :
    (2 : ℝ) ≤ R ^ ((7 : ℝ) / 13) := by
  have hR_pos : (0 : ℝ) < R := by linarith
  have hpow : (2 : ℝ) ^ (13 : ℕ) ≤ R ^ (7 : ℕ) := by
    have h4 : (4 : ℝ) ^ (7 : ℕ) ≤ R ^ (7 : ℕ) := pow_le_pow_left₀ (by norm_num) hR 7
    have h24 : (2 : ℝ) ^ (13 : ℕ) ≤ (4 : ℝ) ^ (7 : ℕ) := by norm_num
    linarith
  have h1 := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ (1 : ℝ) / 13 by norm_num)
  have hL : ((2 : ℝ) ^ (13 : ℕ)) ^ ((1 : ℝ) / 13) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hR' : (R ^ (7 : ℕ)) ^ ((1 : ℝ) / 13) = R ^ ((7 : ℝ) / 13) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; norm_num
  linarith

private lemma inner_KFullOp_nonneg (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    0 ≤ inner ℝ v (KFullOp l v) := by
  rw [inner_KFullOp_eq_sum_hForm]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _

private lemma asymp_AB_bound {R : ℝ} (hR4 : 4 ≤ R) {l0 M : ℕ}
    (hl0_ub : (l0 : ℝ) ≤ R ^ ((7 : ℝ) / 13))
    (hl0_lb : R ^ ((7 : ℝ) / 13) / 2 ≤ (l0 : ℝ))
    (hM_ub : (M : ℝ) ≤ R ^ ((22 : ℝ) / 13))
    (hM_lb : R ^ ((22 : ℝ) / 13) / 2 ≤ (M : ℝ)) :
    (M : ℝ) * (1 - Real.cos (2 * Real.pi / R)) / 2 +
      (6 * (l0 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ) +
       12 * (l0 : ℝ) ^ 2 / (M : ℝ) +
       1728 * R ^ 3 / ((M : ℝ) * (l0 : ℝ) ^ 3)) ≤
      (30000 : ℝ) * R ^ (-(4 : ℝ) / 13) := by
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lb
  have hlam_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / R) := by
    linarith [Real.cos_le_one (2 * Real.pi / R)]
  have hA_bd : (M : ℝ) * (1 - Real.cos (2 * Real.pi / R)) / 2 ≤ 16 * R ^ (-(4 : ℝ) / 13) := by
    have hlam_ub : 1 - Real.cos (2 * Real.pi / R) ≤ 32 / R ^ 2 := by
      have hcos := one_sub_cos_le_half_sq (2 * Real.pi / R)
      have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      have h1 : (2 * Real.pi / R) ^ 2 / 2 = 2 * Real.pi ^ 2 / R ^ 2 := by ring
      have h2 : 2 * Real.pi ^ 2 / R ^ 2 ≤ 32 / R ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg R)
      linarith
    have h1 : (M : ℝ) * (1 - Real.cos (2 * Real.pi / R)) ≤ R ^ ((22 : ℝ) / 13) * (32 / R ^ 2) :=
      mul_le_mul hM_ub hlam_ub hlam_nn (by positivity)
    have h2 : R ^ ((22 : ℝ) / 13) * (32 / R ^ 2) = 32 * R ^ (-(4 : ℝ) / 13) := by
      have hR2 : R ^ 2 = R ^ (2 : ℝ) := (Real.rpow_two R).symm
      rw [hR2, show R ^ ((22 : ℝ) / 13) * (32 / R ^ (2 : ℝ)) =
        32 * (R ^ ((22 : ℝ) / 13) / R ^ (2 : ℝ)) by ring, ← Real.rpow_sub hR_pos]
      congr 2; norm_num
    linarith
  have hB1_bd : 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ) ≤ 12 * R ^ (-(4 : ℝ) / 13) := by
    have hsqrt_M : R ^ ((11 : ℝ) / 13) / 2 ≤ Real.sqrt (M : ℝ) := by
      have hsq : (R ^ ((11 : ℝ) / 13) / 2) ^ 2 ≤ (M : ℝ) := by
        have h1 : (R ^ ((11 : ℝ) / 13) / 2) ^ 2 = R ^ ((22 : ℝ) / 13) / 4 := by
          rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
          congr 1; · congr 1; norm_num
          · norm_num
        rw [h1]; linarith [Real.rpow_pos_of_pos hR_pos ((22 : ℝ) / 13)]
      calc R ^ ((11 : ℝ) / 13) / 2 = Real.sqrt ((R ^ ((11 : ℝ) / 13) / 2) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hsq
    have hrew : 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ) = 6 * (l0 : ℝ) / Real.sqrt (M : ℝ) := by
      have hspos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
      field_simp
      rw [Real.sq_sqrt hM_pos.le]
    rw [hrew]
    have h1 : 6 * (l0 : ℝ) / Real.sqrt (M : ℝ) ≤ 6 * R ^ ((7 : ℝ) / 13) / (R ^ ((11 : ℝ) / 13) / 2) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hsqrt_M
    have h2 : 6 * R ^ ((7 : ℝ) / 13) / (R ^ ((11 : ℝ) / 13) / 2) = 12 * R ^ (-(4 : ℝ) / 13) := by
      rw [show 6 * R ^ ((7 : ℝ) / 13) / (R ^ ((11 : ℝ) / 13) / 2) =
        12 * (R ^ ((7 : ℝ) / 13) / R ^ ((11 : ℝ) / 13)) by ring, ← Real.rpow_sub hR_pos]
      congr 2; norm_num
    linarith
  have hB2_bd : 12 * (l0 : ℝ) ^ 2 / (M : ℝ) ≤ 24 * R ^ (-(4 : ℝ) / 13) := by
    have hl0_sq : (l0 : ℝ) ^ 2 ≤ R ^ ((14 : ℝ) / 13) := by
      calc (l0 : ℝ) ^ 2 ≤ (R ^ ((7 : ℝ) / 13)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl0_ub 2
        _ = R ^ ((14 : ℝ) / 13) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; norm_num
    have h1 : 12 * (l0 : ℝ) ^ 2 / (M : ℝ) ≤ 12 * R ^ ((14 : ℝ) / 13) / (R ^ ((22 : ℝ) / 13) / 2) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hM_lb
    have h2 : 12 * R ^ ((14 : ℝ) / 13) / (R ^ ((22 : ℝ) / 13) / 2) = 24 * R ^ (-(8 : ℝ) / 13) := by
      rw [show 12 * R ^ ((14 : ℝ) / 13) / (R ^ ((22 : ℝ) / 13) / 2) =
        24 * (R ^ ((14 : ℝ) / 13) / R ^ ((22 : ℝ) / 13)) by ring, ← Real.rpow_sub hR_pos]
      congr 2; norm_num
    have h3 : R ^ (-(8 : ℝ) / 13) ≤ R ^ (-(4 : ℝ) / 13) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    linarith
  have hB3_bd : 1728 * R ^ 3 / ((M : ℝ) * (l0 : ℝ) ^ 3) ≤ 27648 * R ^ (-(4 : ℝ) / 13) := by
    have hl0_3 : R ^ ((21 : ℝ) / 13) / 8 ≤ (l0 : ℝ) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hl0_lb 3
      have h2 : (R ^ ((7 : ℝ) / 13) / 2) ^ 3 = R ^ ((21 : ℝ) / 13) / 8 := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
        congr 1; · congr 1; norm_num
        · norm_num
      linarith
    have hden : R ^ ((43 : ℝ) / 13) / 16 ≤ (M : ℝ) * (l0 : ℝ) ^ 3 := by
      have h1 := mul_le_mul hM_lb hl0_3 (by positivity) (by positivity)
      have h2 : (R ^ ((22 : ℝ) / 13) / 2) * (R ^ ((21 : ℝ) / 13) / 8) = R ^ ((43 : ℝ) / 13) / 16 := by
        rw [show (R ^ ((22 : ℝ) / 13) / 2) * (R ^ ((21 : ℝ) / 13) / 8) =
          (R ^ ((22 : ℝ) / 13) * R ^ ((21 : ℝ) / 13)) / 16 by ring, ← Real.rpow_add hR_pos]
        congr 2; norm_num
      linarith
    have h1 : 1728 * R ^ 3 / ((M : ℝ) * (l0 : ℝ) ^ 3) ≤ 1728 * R ^ (3 : ℝ) / (R ^ ((43 : ℝ) / 13) / 16) := by
      have hR3 : R ^ (3 : ℕ) = R ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      rw [hR3]
      exact div_le_div₀ (by positivity) le_rfl (by positivity) hden
    have h2 : 1728 * R ^ (3 : ℝ) / (R ^ ((43 : ℝ) / 13) / 16) = 27648 * R ^ (-(4 : ℝ) / 13) := by
      rw [show 1728 * R ^ (3 : ℝ) / (R ^ ((43 : ℝ) / 13) / 16) =
        27648 * (R ^ (3 : ℝ) / R ^ ((43 : ℝ) / 13)) by ring, ← Real.rpow_sub hR_pos]
      congr 2; norm_num
    linarith
  have hRneg_nn : 0 ≤ R ^ (-(4 : ℝ) / 13) := Real.rpow_nonneg hR_pos.le _
  linarith

private lemma topVec_spectral_ratio (l : ℕ)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (hv_top : IsTopVec (Torus l) ((l + 3) ^ 3) v nu) (hv_ne : v ≠ 0) :
    (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
      ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ)) *
        inner ℝ v (KFullOp l v) ≤ inner ℝ v (HPermOp l v) := by
  let R : ℝ := (l : ℝ) + 3
  let N : ℝ := (((l + 3) ^ 3 : ℕ) : ℝ)
  let lam : ℝ := 1 - Real.cos (2 * Real.pi / R)
  let e : ℝ := torusEnergy l v / N
  let a_raw : ℝ := inner ℝ v (KFullOp l v) / (N ^ 2)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hN_eq : N = R ^ 3 := by dsimp [N, R]; push_cast; ring
  have hN_pos : 0 < N := by rw [hN_eq]; positivity
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; linarith [Real.cos_le_one (2 * Real.pi / R)]
  have he_nn : 0 ≤ e := div_nonneg (torusEnergy_nonneg l v) hN_pos.le
  have ha_nn : 0 ≤ a_raw := div_nonneg (inner_KFullOp_nonneg l v) (sq_nonneg _)
  have hgoal_eq : (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * (lam / N) * inner ℝ v (KFullOp l v) ≤
      inner ℝ v (HPermOp l v) ↔ (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * lam * a_raw ≤ e := by
    rw [inner_HPermOp_eq_torusEnergy]
    dsimp only [e, a_raw]
    constructor <;> intro h
    · have h1 := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hN_pos.le)
      have hL : (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * (lam / N) * inner ℝ v (KFullOp l v) * N⁻¹ =
          (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * lam * (inner ℝ v (KFullOp l v) / N ^ 2) := by
        field_simp
      have hR' : torusEnergy l v * N⁻¹ = torusEnergy l v / N := by ring
      linarith
    · have h1 := mul_le_mul_of_nonneg_right h hN_pos.le
      have hL : (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * lam * (inner ℝ v (KFullOp l v) / N ^ 2) * N =
          (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * (lam / N) * inner ℝ v (KFullOp l v) := by
        field_simp
      have hR' : torusEnergy l v / N * N = torusEnergy l v := by field_simp
      linarith
  rw [hgoal_eq]
  by_cases hl0_case : l = 0
  · subst hl0_case
    have hR3 : R = 3 := by dsimp [R]; norm_num
    have hrpow_le : R ^ ((4 : ℝ) / 13) ≤ 3 := by
      rw [hR3]
      calc (3 : ℝ) ^ ((4 : ℝ) / 13) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have hneg_ge : (1 : ℝ) / 3 ≤ R ^ (-(4 : ℝ) / 13) := by
      rw [show (-(4 : ℝ) / 13) = -((4 : ℝ) / 13) by ring, Real.rpow_neg hR_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hR_pos _) hrpow_le
    have hcoef_le : 1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13) ≤ 0 := by linarith
    have hprod_le : (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * lam * a_raw ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hcoef_le hlam_nn) ha_nn
    exact le_trans hprod_le he_nn
  · have hR4 : 4 ≤ R := by
      dsimp [R]; have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl0_case
      linarith
    have hR1 : 1 ≤ R := by linarith
    let l0 : ℕ := Nat.floor (R ^ ((7 : ℝ) / 13))
    let M : ℕ := Nat.floor (R ^ ((22 : ℝ) / 13))
    have h7_ge2 : (2 : ℝ) ≤ R ^ ((7 : ℝ) / 13) := two_le_rpow_seven_thirteenths hR4
    have h7_leR : R ^ ((7 : ℝ) / 13) ≤ R := by
      calc R ^ ((7 : ℝ) / 13) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        _ = R := Real.rpow_one R
    have hl0_ge2 : 2 ≤ l0 := Nat.le_floor h7_ge2
    have hl0_ge1 : 1 ≤ l0 := by omega
    have hl0_leR : l0 ≤ l + 3 := by
      have h1 : (l0 : ℝ) ≤ R := le_trans (Nat.floor_le (by positivity)) h7_leR
      have hRnat : R = ((l + 3 : ℕ) : ℝ) := by dsimp [R]; push_cast; ring
      rw [hRnat] at h1; exact_mod_cast h1
    have hl0_ub : (l0 : ℝ) ≤ R ^ ((7 : ℝ) / 13) := Nat.floor_le (by positivity)
    have hl0_lb : R ^ ((7 : ℝ) / 13) / 2 ≤ (l0 : ℝ) := by
      have h1 : R ^ ((7 : ℝ) / 13) - 1 < (l0 : ℝ) := by linarith [Nat.lt_floor_add_one (R ^ ((7 : ℝ) / 13))]
      linarith
    have h22_ge2 : (2 : ℝ) ≤ R ^ ((22 : ℝ) / 13) := by
      calc (2 : ℝ) ≤ R := by linarith
        _ = R ^ (1 : ℝ) := (Real.rpow_one R).symm
        _ ≤ R ^ ((22 : ℝ) / 13) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    have hM_ge2 : 2 ≤ M := Nat.le_floor h22_ge2
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM_ub : (M : ℝ) ≤ R ^ ((22 : ℝ) / 13) := Nat.floor_le (by positivity)
    have hM_lb : R ^ ((22 : ℝ) / 13) / 2 ≤ (M : ℝ) := by
      have h1 : R ^ ((22 : ℝ) / 13) - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (R ^ ((22 : ℝ) / 13))]
      linarith
    have hty7 := topVec_ty7 l l0 M hl0_ge1 hl0_leR hv_top.1
    have hd_bd := topVec_d_bound l hv_top hv_ne
    have hd_term : 3 * (d_weight nu / N) * ‖v‖ ^ 2 * ((l0 : ℝ) ^ 3)⁻¹ ≤
        1728 * (N / (l0 : ℝ) ^ 3) * e := by
      have hl0_pos : (0 : ℝ) < (l0 : ℝ) := by exact_mod_cast hl0_ge1
      have h1 : d_weight nu * ‖v‖ ^ 2 ≤ 576 * N ^ 2 * e := by
        dsimp only [e]; rw [show 576 * N ^ 2 * (torusEnergy l v / N) = 576 * N * torusEnergy l v by field_simp]
        exact hd_bd
      have h2 : 3 * (d_weight nu / N) * ‖v‖ ^ 2 * ((l0 : ℝ) ^ 3)⁻¹ =
          (3 / (N * (l0 : ℝ) ^ 3)) * (d_weight nu * ‖v‖ ^ 2) := by field_simp
      have h3 : 1728 * (N / (l0 : ℝ) ^ 3) * e = (3 / (N * (l0 : ℝ) ^ 3)) * (576 * N ^ 2 * e) := by
        field_simp; ring
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hexp_ge0 : 0 ≤ 1 - Real.exp (- (M : ℝ) * lam) := by
      have : Real.exp (- (M : ℝ) * lam) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      linarith
    have hexp_le1 : 1 - Real.exp (- (M : ℝ) * lam) ≤ 1 := by
      linarith [Real.exp_pos (- (M : ℝ) * lam)]
    have hcombine : (1 - Real.exp (- (M : ℝ) * lam)) * a_raw ≤
        ((M : ℝ) + 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) + 12 * (l0 : ℝ) ^ 2 + 1728 * (N / (l0 : ℝ) ^ 3)) * e := by
      have h3l0 : (1 - Real.exp (- (M : ℝ) * lam)) * (3 * (l0 : ℝ) ^ 2 * e) ≤ 3 * (l0 : ℝ) ^ 2 * e :=
        mul_le_of_le_one_left (by positivity) hexp_le1
      have hty7' : (1 - Real.exp (- (M : ℝ) * lam)) * (a_raw - 3 * (l0 : ℝ) ^ 2 * e) -
          3 * (d_weight nu / N) * ‖v‖ ^ 2 * ((l0 : ℝ) ^ 3)⁻¹ ≤
          ((M : ℝ) + 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) + 9 * (l0 : ℝ) ^ 2) * e := hty7
      linarith
    let A : ℝ := (M : ℝ) * lam / 2
    let B : ℝ := 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ) +
      12 * (l0 : ℝ) ^ 2 / (M : ℝ) + 1728 * N / ((M : ℝ) * (l0 : ℝ) ^ 3)
    have hA_nn : 0 ≤ A := by dsimp [A]; positivity
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hmain_AB : (1 - A) * lam * a_raw ≤ (1 + B) * e := by
      have hexp_lb : (M : ℝ) * lam * (1 - A) ≤ 1 - Real.exp (- (M : ℝ) * lam) := by
        have h1 := one_sub_exp_neg_ge (x := (M : ℝ) * lam) (mul_nonneg hM_pos.le hlam_nn)
        have h2 : (M : ℝ) * lam * (1 - A) = (M : ℝ) * lam - ((M : ℝ) * lam) ^ 2 / 2 := by
          dsimp [A]; ring
        have h3 : -((M : ℝ) * lam) = -(M : ℝ) * lam := by ring
        rw [h3] at h1
        linarith
      have hstep1 : (M : ℝ) * ((1 - A) * lam * a_raw) ≤ (M : ℝ) * ((1 + B) * e) := by
        have hL : (M : ℝ) * ((1 - A) * lam * a_raw) = ((M : ℝ) * lam * (1 - A)) * a_raw := by ring
        have hR' : (M : ℝ) * ((1 + B) * e) =
            ((M : ℝ) + 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) + 12 * (l0 : ℝ) ^ 2 +
              1728 * (N / (l0 : ℝ) ^ 3)) * e := by
          dsimp [B]; field_simp; ring
        rw [hL, hR']
        exact le_trans (mul_le_mul_of_nonneg_right hexp_lb ha_nn) hcombine
      exact le_of_mul_le_mul_left hstep1 hM_pos
    have hratio : (1 - A - B) * lam * a_raw ≤ e := by
      have h1B : 0 < 1 + B := by linarith
      have hprod : (1 + B) * ((1 - A - B) * lam * a_raw) ≤ (1 - A) * lam * a_raw := by
        have hcoef : (1 + B) * (1 - A - B) ≤ 1 - A := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hlam_nn ha_nn)
        linarith
      exact le_of_mul_le_mul_left (le_trans hprod hmain_AB) h1B
    have hAB_sum : A + B ≤ (30000 : ℝ) * R ^ (-(4 : ℝ) / 13) := by
      dsimp only [A, B, lam]
      rw [hN_eq]
      exact asymp_AB_bound hR4 hl0_ub hl0_lb hM_ub hM_lb
    have hcoef_le : 1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13) ≤ 1 - A - B := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hlam_nn) ha_nn) hratio

end ElementaryBounds

section SpectralLifting

private lemma exists_eigenvector_of_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hdim : 0 < Module.finrank ℝ E) :
    ∃ (μ : ℝ) (v : E), v ≠ 0 ∧ T v = μ • v := by
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let i0 : Fin (Module.finrank ℝ E) := ⟨0, hdim⟩
  refine ⟨hT.eigenvalues rfl i0, b i0, ?_, hT.apply_eigenvectorBasis rfl i0⟩
  intro h0
  have hnorm : ‖b i0‖ = 1 := b.orthonormal.1 i0
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

private lemma word_operator_comparison_subspace (l : ℕ) :
    ∀ (d : ℕ) (S : Submodule ℝ (ESpace (Word (Torus l) ((l + 3) ^ 3)))),
      Module.finrank ℝ S = d →
      (∀ u ∈ S, HPermOp l u ∈ S) →
      (∀ u ∈ S, KFullOp l u ∈ S) →
      ∀ u ∈ S,
        (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
          ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ)) *
            inner ℝ u (KFullOp l u) ≤ inner ℝ u (HPermOp l u) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro S hdim hH_inv hK_inv u huS
    let α : ℝ := (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
      ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ))
    by_cases hd0 : d = 0
    · subst hd0
      have hSbot : S = ⊥ := Submodule.finrank_eq_zero.mp hdim
      rw [hSbot, Submodule.mem_bot] at huS
      subst huS; simp
    · have hd_pos : 0 < Module.finrank ℝ S := by omega
      let KS : S →ₗ[ℝ] S := (KFullOp l).restrict hK_inv
      have hKS_sym : KS.IsSymmetric := fun x y => KFullOp_isSymmetric l x.1 y.1
      obtain ⟨κ, eK, heK_ne, hKeK⟩ := exists_eigenvector_of_isSymmetric hKS_sym hd_pos
      let Eκ : Submodule ℝ (ESpace (Word (Torus l) ((l + 3) ^ 3))) :=
        LinearMap.ker (KFullOp l - κ • LinearMap.id) ⊓ S
      have heK_mem : eK.1 ∈ Eκ := by
        refine ⟨?_, eK.2⟩
        change eK.1 ∈ LinearMap.ker (KFullOp l - κ • LinearMap.id)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
        exact congr_arg Subtype.val hKeK
      have hEκ_H_inv : ∀ x ∈ Eκ, HPermOp l x ∈ Eκ := by
        intro x hx
        have hxK : KFullOp l x = κ • x := by
          have := LinearMap.mem_ker.mp hx.1
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this
          exact this
        refine ⟨?_, hH_inv x hx.2⟩
        change HPermOp l x ∈ LinearMap.ker (KFullOp l - κ • LinearMap.id)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
        rw [KFullOp_comm_HPermOp, hxK, map_smul]
      have hEκ_pos : 0 < Module.finrank ℝ Eκ := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨eK.1, heK_mem⟩, fun h => heK_ne (Subtype.ext (congr_arg (fun z : Eκ => z.1) h))⟩
      let Hκ : Eκ →ₗ[ℝ] Eκ := (HPermOp l).restrict hEκ_H_inv
      have hHκ_sym : Hκ.IsSymmetric := fun x y => HPermOp_isSymmetric l x.1 y.1
      obtain ⟨μ, e₀, he₀_ne, hHe₀⟩ := exists_eigenvector_of_isSymmetric hHκ_sym hEκ_pos
      have he₀_val_ne : e₀.1 ≠ 0 := fun h => he₀_ne (Subtype.ext h)
      have he₀_H : HPermOp l e₀.1 = μ • e₀.1 := congr_arg Subtype.val hHe₀
      have he₀_K : KFullOp l e₀.1 = κ • e₀.1 := by
        have := LinearMap.mem_ker.mp e₀.2.1
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this
        exact this
      have he₀_S : e₀.1 ∈ S := e₀.2.2
      have hακ_le_μ : α * κ ≤ μ := by
        obtain ⟨v, nu, hv_ne, hvH, hvK, hv_top⟩ :=
          exists_topVec_in_joint_eigenspace l μ κ he₀_val_ne he₀_H he₀_K
        have hrat := topVec_spectral_ratio l hv_top hv_ne
        rw [hvH, hvK, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq] at hrat
        have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
        have hrew : α * (κ * ‖v‖ ^ 2) = (α * κ) * ‖v‖ ^ 2 := by ring
        rw [hrew] at hrat
        exact le_of_mul_le_mul_right hrat hnorm_pos
      let L : Submodule ℝ (ESpace (Word (Torus l) ((l + 3) ^ 3))) := Submodule.span ℝ {e₀.1}
      let S' : Submodule ℝ (ESpace (Word (Torus l) ((l + 3) ^ 3))) := S ⊓ Lᗮ
      have hS'_mem : ∀ x, x ∈ S' ↔ x ∈ S ∧ inner ℝ x e₀.1 = 0 := by
        intro x
        constructor
        · intro hx
          refine ⟨hx.1, ?_⟩
          have h := hx.2 e₀.1 (Submodule.subset_span (Set.mem_singleton _))
          rw [real_inner_comm] at h; exact h
        · intro ⟨hxS, hxo⟩
          refine ⟨hxS, ?_⟩
          intro y hy
          rw [Submodule.mem_span_singleton] at hy
          obtain ⟨r, rfl⟩ := hy
          rw [inner_smul_left, conj_trivial, real_inner_comm, hxo, mul_zero]
      have hS'_H_inv : ∀ x ∈ S', HPermOp l x ∈ S' := by
        intro x hx
        rw [hS'_mem] at hx ⊢
        refine ⟨hH_inv x hx.1, ?_⟩
        rw [HPermOp_isSymmetric l x e₀.1, he₀_H, inner_smul_right, hx.2, mul_zero]
      have hS'_K_inv : ∀ x ∈ S', KFullOp l x ∈ S' := by
        intro x hx
        rw [hS'_mem] at hx ⊢
        refine ⟨hK_inv x hx.1, ?_⟩
        rw [KFullOp_isSymmetric l x e₀.1, he₀_K, inner_smul_right, hx.2, mul_zero]
      have hS'_lt : S' < S := by
        refine lt_of_le_of_ne inf_le_left fun heq => ?_
        have hmem : e₀.1 ∈ S' := heq.symm ▸ he₀_S
        have h0 := (hS'_mem e₀.1).mp hmem
        rw [real_inner_self_eq_norm_sq] at h0
        exact he₀_val_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0.2))
      have hdim_lt : Module.finrank ℝ S' < d := hdim ▸ Submodule.finrank_lt_finrank_of_lt hS'_lt
      let c : ℝ := inner ℝ u e₀.1 / ‖e₀.1‖ ^ 2
      let w : ESpace (Word (Torus l) ((l + 3) ^ 3)) := u - c • e₀.1
      have hnorm_pos : 0 < ‖e₀.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr he₀_val_ne)
      have hw_orth : inner ℝ w e₀.1 = 0 := by
        dsimp only [w, c]
        rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
        field_simp
        ring
      have hw_S' : w ∈ S' := (hS'_mem w).mpr ⟨S.sub_mem huS (S.smul_mem c he₀_S), hw_orth⟩
      have hu_eq : u = c • e₀.1 + w := by dsimp [w]; abel
      have hH_decomp : inner ℝ u (HPermOp l u) = c ^ 2 * μ * ‖e₀.1‖ ^ 2 + inner ℝ w (HPermOp l w) := by
        rw [hu_eq, map_add, map_smul, he₀_H]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq]
        have hcross1 : inner ℝ e₀.1 (HPermOp l w) = 0 := by
          rw [← HPermOp_isSymmetric l e₀.1 w, he₀_H, inner_smul_left, conj_trivial, real_inner_comm, hw_orth, mul_zero]
        have hcross2 : inner ℝ w e₀.1 = 0 := hw_orth
        rw [hcross1, hcross2]; ring
      have hK_decomp : inner ℝ u (KFullOp l u) = c ^ 2 * κ * ‖e₀.1‖ ^ 2 + inner ℝ w (KFullOp l w) := by
        rw [hu_eq, map_add, map_smul, he₀_K]
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq]
        have hcross1 : inner ℝ e₀.1 (KFullOp l w) = 0 := by
          rw [← KFullOp_isSymmetric l e₀.1 w, he₀_K, inner_smul_left, conj_trivial, real_inner_comm, hw_orth, mul_zero]
        have hcross2 : inner ℝ w e₀.1 = 0 := hw_orth
        rw [hcross1, hcross2]; ring
      have hw_ih := ih (Module.finrank ℝ S') hdim_lt S' rfl hS'_H_inv hS'_K_inv w hw_S'
      rw [hH_decomp, hK_decomp]
      have h1 : α * (c ^ 2 * κ * ‖e₀.1‖ ^ 2) ≤ c ^ 2 * μ * ‖e₀.1‖ ^ 2 := by
        have hnn : 0 ≤ c ^ 2 * ‖e₀.1‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        have h2 := mul_le_mul_of_nonneg_right hακ_le_μ hnn
        linarith
      dsimp only [α] at h1
      linarith

theorem word_operator_comparison (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
      ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ)) *
        inner ℝ v (KFullOp l v) ≤ inner ℝ v (HPermOp l v) :=
  word_operator_comparison_subspace l (Module.finrank ℝ _) ⊤ rfl
    (fun _ _ => Submodule.mem_top) (fun _ _ => Submodule.mem_top) v Submodule.mem_top

end SpectralLifting

section PermRestriction

theorem perm_comparison_from_word (l : ℕ) (f : Equiv.Perm (Torus l) → ℝ) :
    let D := fun x y : Torus l => ∑ σ : Equiv.Perm (Torus l), (f (σ.trans (Equiv.swap x y)) - f σ) ^ 2
    (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
      (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ) *
        (∑ x : Torus l, ∑ y : Torus l, D x y) ≤
      ∑ e : Torus l × Fin 3, D e.1 (edgeTip e.1 e.2) := by
  classical
  intro D
  let N : ℕ := (l + 3) ^ 3
  let eX : Torus l ≃ Fin N := Fintype.equivFinOfCardEq (by simp [Torus, N])
  let v : ESpace (Word (Torus l) N) := toE fun w =>
    if h : Function.Bijective w then f (eX.trans (Equiv.ofBijective w h).symm) else 0
  have hD_eq : ∀ x y : Torus l, 4 * hForm (wordAction (Torus l) N) x y v.ofLp = D x y := by
    intro x y
    unfold hForm wordAction
    dsimp only
    rw [Equiv.swap_inv]
    have h4cancel : (4 : ℝ) * ((1 / 4 : ℝ) * ∑ w : Word (Torus l) N,
        (v.ofLp (fun t => w (Equiv.swap x y t)) - v.ofLp w) ^ 2) =
      ∑ w : Word (Torus l) N, (v.ofLp (w ∘ ⇑(Equiv.swap x y)) - v.ofLp w) ^ 2 := by
      have hsum_eq : ∑ w : Word (Torus l) N, (v.ofLp (fun t => w (Equiv.swap x y t)) - v.ofLp w) ^ 2 =
          ∑ w : Word (Torus l) N, (v.ofLp (w ∘ ⇑(Equiv.swap x y)) - v.ofLp w) ^ 2 := rfl
      rw [hsum_eq]; ring
    rw [h4cancel]
    have hsplit : ∑ w : Word (Torus l) N, (v.ofLp (w ∘ ⇑(Equiv.swap x y)) - v.ofLp w) ^ 2 =
        ∑ w ∈ Finset.univ.filter (fun w : Word (Torus l) N => Function.Bijective w),
          (v.ofLp (w ∘ ⇑(Equiv.swap x y)) - v.ofLp w) ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro w _
      by_cases hw : Function.Bijective w
      · rw [ite_eq_left_iff.mpr fun h => absurd hw h]
      · have hw' : ¬ Function.Bijective (w ∘ ⇑(Equiv.swap x y)) := fun hb => by
          apply hw
          have : w = (w ∘ ⇑(Equiv.swap x y)) ∘ ⇑(Equiv.swap x y) :=
            funext fun t => by simp [Function.comp_apply]
          rw [this]
          exact hb.comp (Equiv.swap x y).bijective
        rw [ite_eq_right_iff.mpr fun h => absurd h hw]
        dsimp only [v, toE]
        rw [dite_eq_right_iff.mpr fun h => absurd h hw',
          dite_eq_right_iff.mpr fun h => absurd h hw]
        ring
    rw [hsplit]
    dsimp only [D]
    symm
    refine Finset.sum_bij (fun (σ : Equiv.Perm (Torus l)) _ => fun t => eX (σ.symm t)) ?_ ?_ ?_ ?_
    · intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eX.bijective.comp σ.symm.bijective⟩
    · intro σ₁ _ σ₂ _ heq
      apply Equiv.symm_bijective.injective
      refine Equiv.ext fun t => ?_
      exact eX.injective (congr_fun heq t)
    · intro w hw
      have hbij : Function.Bijective w := (Finset.mem_filter.mp hw).2
      refine ⟨eX.trans (Equiv.ofBijective w hbij).symm, Finset.mem_univ _, ?_⟩
      funext t
      rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.ofBijective_apply]
    · intro σ _
      have hb1 : Function.Bijective (fun t => eX (σ.symm t)) := eX.bijective.comp σ.symm.bijective
      have hb2 : Function.Bijective ((fun t => eX (σ.symm t)) ∘ ⇑(Equiv.swap x y)) :=
        hb1.comp (Equiv.swap x y).bijective
      have h1 : eX.trans (Equiv.ofBijective (fun t => eX (σ.symm t)) hb1).symm = σ := by
        refine Equiv.ext fun t => ?_
        apply (Equiv.ofBijective (fun t => eX (σ.symm t)) hb1).injective
        simp [Equiv.ofBijective_apply]
      have h2 : eX.trans (Equiv.ofBijective ((fun t => eX (σ.symm t)) ∘ ⇑(Equiv.swap x y)) hb2).symm =
          σ.trans (Equiv.swap x y) := by
        refine Equiv.ext fun t => ?_
        apply (Equiv.ofBijective ((fun t => eX (σ.symm t)) ∘ ⇑(Equiv.swap x y)) hb2).injective
        simp [Equiv.ofBijective_apply, Function.comp_apply]
      dsimp only [v, toE]
      split_ifs
      rw [h1, h2]
  have hword := word_operator_comparison l v
  rw [inner_KFullOp_eq_sum_hForm, inner_HPermOp_eq_torusEnergy] at hword
  unfold torusEnergy at hword
  have h4 := mul_le_mul_of_nonneg_left hword (show (0 : ℝ) ≤ 4 by norm_num)
  have hL : 4 * ((1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
        ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (N : ℝ)) *
        ∑ x : Torus l, ∑ y : Torus l, hForm (wordAction (Torus l) N) x y v.ofLp) =
      (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
        (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (N : ℝ) *
        ∑ x : Torus l, ∑ y : Torus l, D x y := by
    have hsumK : 4 * ∑ x : Torus l, ∑ y : Torus l, hForm (wordAction (Torus l) N) x y v.ofLp =
        ∑ x : Torus l, ∑ y : Torus l, D x y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
      exact hD_eq x y
    rw [show 4 * ((1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
          ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (N : ℝ)) *
          ∑ x : Torus l, ∑ y : Torus l, hForm (wordAction (Torus l) N) x y v.ofLp) =
        (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13)) *
          (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (N : ℝ) *
          (4 * ∑ x : Torus l, ∑ y : Torus l, hForm (wordAction (Torus l) N) x y v.ofLp) by ring,
      hsumK]
  have hR : 4 * ∑ e : Torus l × Fin 3, hForm (wordAction (Torus l) N) e.1 (edgeTip e.1 e.2) v.ofLp =
      ∑ e : Torus l × Fin 3, D e.1 (edgeTip e.1 e.2) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e _
    exact hD_eq e.1 (edgeTip e.1 e.2)
  linarith

end PermRestriction

end FerroPermCmp

theorem Conjectures.EdgePublic.FerroPermutationComparison : (by
  classical
  exact (let X := fun l : ℕ => Fin 3 → ZMod (l+3)
let E := fun l : ℕ => X l × Fin 3
let V := fun l : ℕ => (l+3)^3
let tip := fun {l : ℕ} (e : E l) => fun i : Fin 3 => e.1 i + if i=e.2 then 1 else 0
let net := fun {l n : ℕ} (e : Fin n → E l) =>
 (List.finRange n).foldl (fun (a : Equiv.Perm (X l)) i => a.trans (Equiv.swap (e i).1 (tip (e i)))) 1
let len := fun {l : ℕ} (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l+1)).filter (fun j => decide (0<j ∧ (σ^j) x = x))).headD 0
let wt := fun {l : ℕ} (h : ℝ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (2*Real.cosh (h*(len σ x:ℝ)/2))^((1:ℝ)/len σ x)
let tot := fun (l : ℕ) (β : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 ∑' n : ℕ, (β/2)^n/(n.factorial:ℝ)*(∑ e : Fin n → E l, f (net e))
let av := fun (l : ℕ) (β h : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 tot l β (fun σ => wt h σ*f σ)/tot l β (wt h)

let R := fun l : ℕ => (l:ℝ)+3
let gap := fun l => 1-Real.cos (2*Real.pi/R l)
let bg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-3*(V l:ℝ)*t/2)*tot l t f
let Z := fun l t => bg l t (wt 0)

∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, ∀ f : Equiv.Perm (X l) → ℝ,
 let D := fun x y : X l => ∑ σ : Equiv.Perm (X l), (f (σ.trans (Equiv.swap x y))-f σ)^2
 (1-C*R l^(-(4:ℝ)/13))*gap l/(V l:ℝ)*(∑ x, ∑ y, D x y) ≤ ∑ e : E l, D e.1 (tip e))) := by
  refine ⟨30000, by norm_num, fun l f => ?_⟩
  exact FerroPermCmp.perm_comparison_from_word l f
