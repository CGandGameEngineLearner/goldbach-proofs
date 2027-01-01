import Mathlib
import Conjectures.EdgePublic.FerroPermutationComparison.SmoothingWalk

-- The comparison and spectral argument are adapted from the verified
-- Conjectures.EdgePublic.FerroPermutationComparison. Restricting to two
-- colours permits the single-block tail bound and a different choice of scales.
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

private lemma inner_KFullOp_nonneg (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    0 ≤ inner ℝ v (KFullOp l v) := by
  rw [inner_KFullOp_eq_sum_hForm]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hForm_nonneg _ _ _ _

private lemma asymp_AB_bound {R : ℝ} (hR4 : 4 ≤ R) {l0 M : ℕ}
    (hl0_ub : (l0 : ℝ) ≤ R ^ ((4 : ℝ) / 13))
    (hl0_lb : R ^ ((4 : ℝ) / 13) / 2 ≤ (l0 : ℝ))
    (hM_ub : (M : ℝ) ≤ R ^ ((20 : ℝ) / 13))
    (hM_lb : R ^ ((20 : ℝ) / 13) / 2 ≤ (M : ℝ)) :
    (M : ℝ) * (1 - Real.cos (2 * Real.pi / R)) / 2 +
      (6 * (l0 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ) +
       12 * (l0 : ℝ) ^ 2 / (M : ℝ) +
       36 * R ^ 2 / ((M : ℝ) * (l0 : ℝ) ^ 3)) ≤
      (30000 : ℝ) * R ^ (-(6 : ℝ) / 13) := by
  have hR_pos : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lb
  have hlam_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / R) := by
    linarith [Real.cos_le_one (2 * Real.pi / R)]
  have hA_bd : (M : ℝ) * (1 - Real.cos (2 * Real.pi / R)) / 2 ≤ 16 * R ^ (-(6 : ℝ) / 13) := by
    have hlam_ub : 1 - Real.cos (2 * Real.pi / R) ≤ 32 / R ^ 2 := by
      have hcos := one_sub_cos_le_half_sq (2 * Real.pi / R)
      have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
      have h1 : (2 * Real.pi / R) ^ 2 / 2 = 2 * Real.pi ^ 2 / R ^ 2 := by ring
      have h2 : 2 * Real.pi ^ 2 / R ^ 2 ≤ 32 / R ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg R)
      linarith
    have h1 : (M : ℝ) * (1 - Real.cos (2 * Real.pi / R)) ≤ R ^ ((20 : ℝ) / 13) * (32 / R ^ 2) :=
      mul_le_mul hM_ub hlam_ub hlam_nn (by positivity)
    have h2 : R ^ ((20 : ℝ) / 13) * (32 / R ^ 2) = 32 * R ^ (-(6 : ℝ) / 13) := by
      have hR2 : R ^ 2 = R ^ (2 : ℝ) := (Real.rpow_two R).symm
      rw [hR2, show R ^ ((20 : ℝ) / 13) * (32 / R ^ (2 : ℝ)) =
        32 * (R ^ ((20 : ℝ) / 13) / R ^ (2 : ℝ)) by ring, ← Real.rpow_sub hR_pos]
      congr 2; norm_num
    linarith
  have hB1_bd : 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ) ≤ 12 * R ^ (-(6 : ℝ) / 13) := by
    have hsqrt_M : R ^ ((10 : ℝ) / 13) / 2 ≤ Real.sqrt (M : ℝ) := by
      have hsq : (R ^ ((10 : ℝ) / 13) / 2) ^ 2 ≤ (M : ℝ) := by
        have h1 : (R ^ ((10 : ℝ) / 13) / 2) ^ 2 = R ^ ((20 : ℝ) / 13) / 4 := by
          rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
          congr 1; · congr 1; norm_num
          · norm_num
        rw [h1]; linarith [Real.rpow_pos_of_pos hR_pos ((20 : ℝ) / 13)]
      calc R ^ ((10 : ℝ) / 13) / 2 = Real.sqrt ((R ^ ((10 : ℝ) / 13) / 2) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hsq
    have hrew : 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ) = 6 * (l0 : ℝ) / Real.sqrt (M : ℝ) := by
      have hspos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
      field_simp
      rw [Real.sq_sqrt hM_pos.le]
    rw [hrew]
    have h1 : 6 * (l0 : ℝ) / Real.sqrt (M : ℝ) ≤ 6 * R ^ ((4 : ℝ) / 13) / (R ^ ((10 : ℝ) / 13) / 2) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hsqrt_M
    have h2 : 6 * R ^ ((4 : ℝ) / 13) / (R ^ ((10 : ℝ) / 13) / 2) = 12 * R ^ (-(6 : ℝ) / 13) := by
      rw [show 6 * R ^ ((4 : ℝ) / 13) / (R ^ ((10 : ℝ) / 13) / 2) =
        12 * (R ^ ((4 : ℝ) / 13) / R ^ ((10 : ℝ) / 13)) by ring, ← Real.rpow_sub hR_pos]
      congr 2; norm_num
    linarith
  have hB2_bd : 12 * (l0 : ℝ) ^ 2 / (M : ℝ) ≤ 24 * R ^ (-(6 : ℝ) / 13) := by
    have hl0_sq : (l0 : ℝ) ^ 2 ≤ R ^ ((8 : ℝ) / 13) := by
      calc (l0 : ℝ) ^ 2 ≤ (R ^ ((4 : ℝ) / 13)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hl0_ub 2
        _ = R ^ ((8 : ℝ) / 13) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; norm_num
    have h1 : 12 * (l0 : ℝ) ^ 2 / (M : ℝ) ≤ 12 * R ^ ((8 : ℝ) / 13) / (R ^ ((20 : ℝ) / 13) / 2) :=
      div_le_div₀ (by positivity) (by linarith) (by positivity) hM_lb
    have h2 : 12 * R ^ ((8 : ℝ) / 13) / (R ^ ((20 : ℝ) / 13) / 2) = 24 * R ^ (-(12 : ℝ) / 13) := by
      rw [show 12 * R ^ ((8 : ℝ) / 13) / (R ^ ((20 : ℝ) / 13) / 2) =
        24 * (R ^ ((8 : ℝ) / 13) / R ^ ((20 : ℝ) / 13)) by ring, ← Real.rpow_sub hR_pos]
      congr 2; norm_num
    have h3 : R ^ (-(12 : ℝ) / 13) ≤ R ^ (-(6 : ℝ) / 13) :=
      Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    linarith
  have hB3_bd : 36 * R ^ 2 / ((M : ℝ) * (l0 : ℝ) ^ 3) ≤ 576 * R ^ (-(6 : ℝ) / 13) := by
    have hl0_3 : R ^ ((12 : ℝ) / 13) / 8 ≤ (l0 : ℝ) ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hl0_lb 3
      have h2 : (R ^ ((4 : ℝ) / 13) / 2) ^ 3 = R ^ ((12 : ℝ) / 13) / 8 := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]
        congr 1; · congr 1; norm_num
        · norm_num
      linarith
    have hden : R ^ ((32 : ℝ) / 13) / 16 ≤ (M : ℝ) * (l0 : ℝ) ^ 3 := by
      have h1 := mul_le_mul hM_lb hl0_3 (by positivity) (by positivity)
      have h2 : (R ^ ((20 : ℝ) / 13) / 2) * (R ^ ((12 : ℝ) / 13) / 8) = R ^ ((32 : ℝ) / 13) / 16 := by
        rw [show (R ^ ((20 : ℝ) / 13) / 2) * (R ^ ((12 : ℝ) / 13) / 8) =
          (R ^ ((20 : ℝ) / 13) * R ^ ((12 : ℝ) / 13)) / 16 by ring, ← Real.rpow_add hR_pos]
        congr 2; norm_num
      linarith
    have h1 : 36 * R ^ 2 / ((M : ℝ) * (l0 : ℝ) ^ 3) ≤ 36 * R ^ (2 : ℝ) / (R ^ ((32 : ℝ) / 13) / 16) := by
      have hR3 : R ^ (2 : ℕ) = R ^ (2 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      rw [hR3]
      exact div_le_div₀ (by positivity) le_rfl (by positivity) hden
    have h2 : 36 * R ^ (2 : ℝ) / (R ^ ((32 : ℝ) / 13) / 16) = 576 * R ^ (-(6 : ℝ) / 13) := by
      rw [show 36 * R ^ (2 : ℝ) / (R ^ ((32 : ℝ) / 13) / 16) =
        576 * (R ^ (2 : ℝ) / R ^ ((32 : ℝ) / 13)) by ring, ← Real.rpow_sub hR_pos]
      congr 2; norm_num
    linarith
  have hRneg_nn : 0 ≤ R ^ (-(6 : ℝ) / 13) := Real.rpow_nonneg hR_pos.le _
  linarith

private lemma topVec_spectral_ratio (l : ℕ)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (hv_top : IsTopVec (Torus l) ((l + 3) ^ 3) v nu) (hv_ne : v ≠ 0)
    (hnu : ∀ i, 2 ≤ i.val → nu i = 0) :
    (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(6 : ℝ) / 13)) *
      ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ)) *
        inner ℝ v (KFullOp l v) ≤ inner ℝ v (HPermOp l v) := by
  let R : ℝ := (l : ℝ) + 3
  let N : ℝ := (((l + 3) ^ 3 : ℕ) : ℝ)
  let lam : ℝ := 1 - Real.cos (2 * Real.pi / R)
  let e : ℝ := torusEnergy l v / N
  let a_raw : ℝ := inner ℝ v (KFullOp l v) / (N ^ 2)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hlam_nn : 0 ≤ lam := by dsimp [lam]; linarith [Real.cos_le_one (2 * Real.pi / R)]
  have he_nn : 0 ≤ e := div_nonneg (torusEnergy_nonneg l v) hN_pos.le
  have ha_nn : 0 ≤ a_raw := div_nonneg (inner_KFullOp_nonneg l v) (sq_nonneg _)
  have hgoal_eq : (1 - (30000 : ℝ) * R ^ (-(6 : ℝ) / 13)) * (lam / N) * inner ℝ v (KFullOp l v) ≤
      inner ℝ v (HPermOp l v) ↔ (1 - (30000 : ℝ) * R ^ (-(6 : ℝ) / 13)) * lam * a_raw ≤ e := by
    rw [inner_HPermOp_eq_torusEnergy]
    dsimp only [e, a_raw]
    constructor <;> intro h
    · have h1 := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hN_pos.le)
      have hL : (1 - (30000 : ℝ) * R ^ (-(6 : ℝ) / 13)) * (lam / N) * inner ℝ v (KFullOp l v) * N⁻¹ =
          (1 - (30000 : ℝ) * R ^ (-(6 : ℝ) / 13)) * lam * (inner ℝ v (KFullOp l v) / N ^ 2) := by
        field_simp
      have hR' : torusEnergy l v * N⁻¹ = torusEnergy l v / N := by ring
      linarith
    · have h1 := mul_le_mul_of_nonneg_right h hN_pos.le
      have hL : (1 - (30000 : ℝ) * R ^ (-(6 : ℝ) / 13)) * lam * (inner ℝ v (KFullOp l v) / N ^ 2) * N =
          (1 - (30000 : ℝ) * R ^ (-(6 : ℝ) / 13)) * (lam / N) * inner ℝ v (KFullOp l v) := by
        field_simp
      have hR' : torusEnergy l v / N * N = torusEnergy l v := by field_simp
      linarith
  rw [hgoal_eq]
  by_cases hl0_case : l = 0
  · subst hl0_case
    have hR3 : R = 3 := by dsimp [R]; norm_num
    have hrpow_le : R ^ ((6 : ℝ) / 13) ≤ 3 := by
      rw [hR3]
      calc (3 : ℝ) ^ ((6 : ℝ) / 13) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have hneg_ge : (1 : ℝ) / 3 ≤ R ^ (-(6 : ℝ) / 13) := by
      rw [show (-(6 : ℝ) / 13) = -((6 : ℝ) / 13) by ring, Real.rpow_neg hR_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hR_pos _) hrpow_le
    have hcoef_le : 1 - (30000 : ℝ) * R ^ (-(6 : ℝ) / 13) ≤ 0 := by linarith
    have hprod_le : (1 - (30000 : ℝ) * R ^ (-(6 : ℝ) / 13)) * lam * a_raw ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hcoef_le hlam_nn) ha_nn
    exact le_trans hprod_le he_nn
  · have hR4 : 4 ≤ R := by
      dsimp [R]; have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl0_case
      linarith
    have hR1 : 1 ≤ R := by linarith
    let l0 : ℕ := Nat.floor (R ^ ((4 : ℝ) / 13))
    let M : ℕ := Nat.floor (R ^ ((20 : ℝ) / 13))
    have h7_ge1 : (1 : ℝ) ≤ R ^ ((4 : ℝ) / 13) := Real.one_le_rpow hR1 (by norm_num)
    have h7_leR : R ^ ((4 : ℝ) / 13) ≤ R := by
      calc R ^ ((4 : ℝ) / 13) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        _ = R := Real.rpow_one R
    have hl0_ge1 : 1 ≤ l0 := Nat.le_floor h7_ge1
    have hl0_leR : l0 ≤ l + 3 := by
      have h1 : (l0 : ℝ) ≤ R := le_trans (Nat.floor_le (by positivity)) h7_leR
      have hRnat : R = ((l + 3 : ℕ) : ℝ) := by dsimp [R]; push_cast; ring
      rw [hRnat] at h1; exact_mod_cast h1
    have hl0_ub : (l0 : ℝ) ≤ R ^ ((4 : ℝ) / 13) := Nat.floor_le (by positivity)
    have hl0_lb : R ^ ((4 : ℝ) / 13) / 2 ≤ (l0 : ℝ) := by
      have h1 : R ^ ((4 : ℝ) / 13) - 1 < (l0 : ℝ) := by linarith [Nat.lt_floor_add_one (R ^ ((4 : ℝ) / 13))]
      have h2 : (1:ℝ) ≤ (l0:ℝ) := by exact_mod_cast hl0_ge1
      linarith
    have h22_ge2 : (2 : ℝ) ≤ R ^ ((20 : ℝ) / 13) := by
      calc (2 : ℝ) ≤ R := by linarith
        _ = R ^ (1 : ℝ) := (Real.rpow_one R).symm
        _ ≤ R ^ ((20 : ℝ) / 13) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
    have hM_ge2 : 2 ≤ M := Nat.le_floor h22_ge2
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hM_ub : (M : ℝ) ≤ R ^ ((20 : ℝ) / 13) := Nat.floor_le (by positivity)
    have hM_lb : R ^ ((20 : ℝ) / 13) / 2 ≤ (M : ℝ) := by
      have h1 : R ^ ((20 : ℝ) / 13) - 1 < (M : ℝ) := by linarith [Nat.lt_floor_add_one (R ^ ((20 : ℝ) / 13))]
      linarith
    have hty7 := topVec_ty7 l l0 M hl0_ge1 hl0_leR hv_top.1
    -- Only the first nonzero colour can contribute. One block suffices.
    have hd_bd : d_weight nu * ‖v‖ ^ 2 ≤ 12 * R ^ 2 * torusEnergy l v := by
      have hq := torus_topVec_tail_q l 1 (by decide) (by omega) hv_top hv_ne
      have heq : d_weight nu =
          ((∑ a ∈ Finset.univ.filter (fun a : Fin ((l+3)^3) => 1 ≤ a.val), nu a : ℕ) : ℝ) := by
        rw [d_weight, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : 2 ≤ a.val
        · simp [hnu a ha]
        · rcases (show a.val = 0 ∨ a.val = 1 by omega) with h|h <;> simp [h]
      rw [heq]
      simpa [R] using hq
    have hd_term : 3 * (d_weight nu / N) * ‖v‖ ^ 2 * ((l0 : ℝ) ^ 3)⁻¹ ≤
        36 * (R ^ 2 / (l0 : ℝ) ^ 3) * e := by
      have hl0_pos : (0 : ℝ) < (l0 : ℝ) := by exact_mod_cast hl0_ge1
      have h1 : d_weight nu * ‖v‖ ^ 2 ≤ 12 * R ^ 2 * N * e := by
        dsimp only [e]; rw [show 12 * R ^ 2 * N * (torusEnergy l v / N) = 12 * R ^ 2 * torusEnergy l v by field_simp]
        exact hd_bd
      have h2 : 3 * (d_weight nu / N) * ‖v‖ ^ 2 * ((l0 : ℝ) ^ 3)⁻¹ =
          (3 / (N * (l0 : ℝ) ^ 3)) * (d_weight nu * ‖v‖ ^ 2) := by field_simp
      have h3 : 36 * (R ^ 2 / (l0 : ℝ) ^ 3) * e = (3 / (N * (l0 : ℝ) ^ 3)) * (12 * R ^ 2 * N * e) := by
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
        ((M : ℝ) + 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) + 12 * (l0 : ℝ) ^ 2 + 36 * (R ^ 2 / (l0 : ℝ) ^ 3)) * e := by
      have h3l0 : (1 - Real.exp (- (M : ℝ) * lam)) * (3 * (l0 : ℝ) ^ 2 * e) ≤ 3 * (l0 : ℝ) ^ 2 * e :=
        mul_le_of_le_one_left (by positivity) hexp_le1
      have hty7' : (1 - Real.exp (- (M : ℝ) * lam)) * (a_raw - 3 * (l0 : ℝ) ^ 2 * e) -
          3 * (d_weight nu / N) * ‖v‖ ^ 2 * ((l0 : ℝ) ^ 3)⁻¹ ≤
          ((M : ℝ) + 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) + 9 * (l0 : ℝ) ^ 2) * e := hty7
      linarith
    let A : ℝ := (M : ℝ) * lam / 2
    let B : ℝ := 6 * (l0 : ℝ) * Real.sqrt (M : ℝ) / (M : ℝ) +
      12 * (l0 : ℝ) ^ 2 / (M : ℝ) + 36 * R ^ 2 / ((M : ℝ) * (l0 : ℝ) ^ 3)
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
              36 * (R ^ 2 / (l0 : ℝ) ^ 3)) * e := by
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
    have hAB_sum : A + B ≤ (30000 : ℝ) * R ^ (-(6 : ℝ) / 13) := by
      dsimp only [A, B, lam]
      exact asymp_AB_bound hR4 hl0_ub hl0_lb hM_ub hM_lb
    have hcoef_le : 1 - (30000 : ℝ) * R ^ (-(6 : ℝ) / 13) ≤ 1 - A - B := by linarith
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le hlam_nn) ha_nn) hratio

end ElementaryBounds

section SpectralLifting

private def twoWordSpace (X : Type*) [Fintype X] (N : ℕ) :
    Submodule ℝ (ESpace (Word X N)) where
  toAddSubmonoid :=
    ⟨⟨{v : ESpace (Word X N) | ∀ w : Word X N, (¬ ∀ x, (w x).val < 2) → v.ofLp w = 0}, by
      intro u v hu hv w hw
      change u.ofLp w + v.ofLp w = 0
      rw [hu w hw, hv w hw, add_zero]⟩, by intro w hw; rfl⟩
  smul_mem' := by
    intro c v hv w hw
    change c * v.ofLp w = 0
    rw [hv w hw, mul_zero]

private lemma swapFormOp_twoWordSpace {X : Type*} [Fintype X] [DecidableEq X]
    (N : ℕ) (x y : X) (v : ESpace (Word X N)) (hv : v ∈ twoWordSpace X N) :
    swapFormOp N x y v ∈ twoWordSpace X N := by
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  refine (twoWordSpace X N).smul_mem _ ((twoWordSpace X N).sub_mem hv ?_)
  intro w hw
  rw [actOp_apply]
  apply hv
  intro h
  apply hw
  intro i
  simpa using h (Equiv.swap x y i)

private noncomputable def twoWeightProj (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ) :
    ESpace (Word (Torus l) ((l + 3) ^ 3)) →ₗ[ℝ] ESpace (Word (Torus l) ((l + 3) ^ 3)) where
  toFun v := toE fun w => if colorCount w = nu then v.ofLp w else 0
  map_add' v₁ v₂ := by
    ext w; simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c v := by
    ext w; simp only [toE, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; split_ifs <;> ring

private lemma twoWeightProj_comm_actOp (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ)
    (σ : Equiv.Perm (Torus l)) (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    twoWeightProj l nu (actOp (Torus l) ((l + 3) ^ 3) σ v) =
      actOp (Torus l) ((l + 3) ^ 3) σ (twoWeightProj l nu v) := by
  ext w
  simp only [twoWeightProj, LinearMap.coe_mk, AddHom.coe_mk, actOp_apply, toE, WithLp.ofLp_toLp]
  have hcc : colorCount (w ∘ ⇑σ) = colorCount w := funext fun a => colorCount_comp_perm w σ a
  rw [hcc]

private lemma twoWeightProj_comm_HPermOp (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    HPermOp l (twoWeightProj l nu v) = twoWeightProj l nu (HPermOp l v) := by
  unfold HPermOp
  simp only [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl; intro e _
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub]
  rw [twoWeightProj_comm_actOp]

private lemma twoWeightProj_comm_KFullOp (l : ℕ) (nu : Fin ((l + 3) ^ 3) → ℕ)
    (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) :
    KFullOp l (twoWeightProj l nu v) = twoWeightProj l nu (KFullOp l v) := by
  unfold KFullOp
  simp only [LinearMap.sum_apply, map_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    map_smul, map_sub]
  rw [twoWeightProj_comm_actOp]

private lemma exists_topVec_in_joint_eigenspace_two (l : ℕ) (E κ : ℝ)
    {u : ESpace (Word (Torus l) ((l + 3) ^ 3))} (hu_ne : u ≠ 0)
    (huH : HPermOp l u = E • u) (huK : KFullOp l u = κ • u)
    (hu2 : u ∈ twoWordSpace (Torus l) ((l + 3) ^ 3)) :
    ∃ (v : ESpace (Word (Torus l) ((l + 3) ^ 3))) (nu : Fin ((l + 3) ^ 3) → ℕ),
      v ≠ 0 ∧ HPermOp l v = E • v ∧ KFullOp l v = κ • v ∧
      IsTopVec (Torus l) ((l + 3) ^ 3) v nu ∧ (∀ i, 2 ≤ i.val → nu i = 0) := by
  classical
  let N := (l + 3) ^ 3
  let Good : Finset (Fin N → Fin (N + 1)) :=
    Finset.univ.filter fun f =>
      (∀ i : Fin N, 2 ≤ i.val → (f i).1 = 0) ∧
      ∃ v : ESpace (Word (Torus l) N), v ≠ 0 ∧ HPermOp l v = E • v ∧ KFullOp l v = κ • v ∧
        v ∈ WeightSpace (Torus l) N (fun a => (f a).1)
  have hGood_ne : Good.Nonempty := by
    have hex_w : ∃ w₀ : Word (Torus l) N, u.ofLp w₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hu_ne (by ext w; exact h0 w)
    obtain ⟨w₀, hw₀⟩ := hex_w
    let nu₀ := colorCount w₀
    have hnu₀_lt : ∀ a : Fin N, nu₀ a < N + 1 := by
      intro a
      have h1 : nu₀ a ≤ Fintype.card (Torus l) := Finset.card_le_univ _
      have hcard : Fintype.card (Torus l) = N := by simp [Torus, N]
      omega
    let f₀ : Fin N → Fin (N + 1) := fun a => ⟨nu₀ a, hnu₀_lt a⟩
    have hf₀ : ∀ i : Fin N, 2 ≤ i.val → (f₀ i).1 = 0 := by
      intro i hi
      have hw₂ : ∀ x, (w₀ x).val < 2 := by
        by_contra h; exact hw₀ (hu2 w₀ h)
      change (Finset.univ.filter (fun x => w₀ x = i)).card = 0
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have hx' := hw₂ x
      rw [(Finset.mem_filter.mp hx).2] at hx'
      omega
    refine ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀, twoWeightProj l nu₀ u, ?_, ?_, ?_, ?_⟩⟩
    · intro h0
      have := congr_arg (fun x => x.ofLp w₀) h0
      simp [twoWeightProj, toE, nu₀] at this
      exact hw₀ this
    · rw [twoWeightProj_comm_HPermOp, huH, map_smul]
    · rw [twoWeightProj_comm_KFullOp, huK, map_smul]
    · intro w hw
      have hne : colorCount w ≠ nu₀ := hw
      simp [twoWeightProj, toE, hne]
  let score : (Fin N → Fin (N + 1)) → ℕ := fun f => ∑ a : Fin N, (f a).1 * (N + 1) ^ (N - 1 - a.1)
  obtain ⟨f_max, hf_mem, hf_max⟩ := Finset.exists_max_image Good score hGood_ne
  obtain ⟨hf₂, v, hv_ne, hvH, hvK, hvW⟩ := (Finset.mem_filter.mp hf_mem).2
  refine ⟨v, fun a => (f_max a).1, hv_ne, hvH, hvK, ⟨hvW, ?_⟩, hf₂⟩
  intro a b hab
  by_contra hT_ne
  let wv := T_op (Torus l) N a b v
  have hwvH : HPermOp l wv = E • wv := by dsimp [wv]; rw [HPermOp_comm_T_op, hvH, map_smul]
  have hwvK : KFullOp l wv = κ • wv := by dsimp [wv]; rw [KFullOp_comm_T_op, hvK, map_smul]
  have hfb_pos : 1 ≤ (f_max b).1 := by
    have hex_w : ∃ w₀ : Word (Torus l) N, wv.ofLp w₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hT_ne (by ext w; exact h0 w)
    obtain ⟨w₀, hw₀⟩ := hex_w
    rw [T_op_apply] at hw₀
    have hex_x : ∃ x : Torus l, w₀ x = a ∧ v.ofLp (Function.update w₀ x b) ≠ 0 := by
      by_contra h0; push Not at h0
      apply hw₀; apply Finset.sum_eq_zero; intro x _
      split_ifs with hx
      · exact h0 x hx
      · rfl
    obtain ⟨x, _, hv_upd⟩ := hex_x
    have hcc : colorCount (Function.update w₀ x b) = fun c => (f_max c).1 := by
      by_contra hne; exact hv_upd (hvW _ hne)
    have hpos : 0 < colorCount (Function.update w₀ x b) b :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp⟩⟩
    have := congr_fun hcc b
    omega
  have hfa_lt : (f_max a).1 + 1 < N + 1 := by
    have hex_w : ∃ w₀ : Word (Torus l) N, v.ofLp w₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hv_ne (by ext w; exact h0 w)
    obtain ⟨w₀, hw₀⟩ := hex_w
    have hcc : colorCount w₀ = fun c => (f_max c).1 := by
      by_contra hne; exact hw₀ (hvW _ hne)
    have hsum : ∑ c : Fin N, (f_max c).1 = N := by
      have h1 := sum_colorCount w₀
      have hcard : Fintype.card (Torus l) = N := by simp [Torus, N]
      rw [hcard, hcc] at h1
      exact h1
    have hpair : (f_max a).1 + (f_max b).1 ≤ ∑ c : Fin N, (f_max c).1 := by
      have hsub : ({a, b} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun c : Fin N => (f_max c).1) hsub
      rw [Finset.sum_pair (ne_of_lt hab)] at hle
      exact hle
    omega
  let f' : Fin N → Fin (N + 1) := fun c =>
    if c = a then ⟨(f_max a).1 + 1, hfa_lt⟩
    else if c = b then ⟨(f_max b).1 - 1, by have := (f_max b).2; omega⟩
    else f_max c
  have hwv_W : wv ∈ WeightSpace (Torus l) N (fun c => (f' c).1) := by
    intro w hw
    rw [T_op_apply]
    apply Finset.sum_eq_zero; intro x _
    split_ifs with hx
    · apply hvW
      intro hcc
      apply hw
      funext c
      have hc_upd : colorCount (Function.update w x b) c = (f_max c).1 := congr_fun hcc c
      have hrel : ∀ c : Fin N, colorCount (Function.update w x b) c =
          if c = b then (if w x = b then colorCount w b else colorCount w b + 1)
          else if c = w x then colorCount w c - 1 else colorCount w c := by
        intro c
        unfold colorCount
        have hne_ab : a ≠ b := ne_of_lt hab
        by_cases hcb : c = b
        · subst hcb
          have hwx_ne : w x ≠ c := by rw [hx]; exact hne_ab
          simp only [ite_true, hwx_ne, ite_false]
          have hfilt : Finset.univ.filter (fun y : Torus l => Function.update w x c y = c) =
              insert x (Finset.univ.filter fun y : Torus l => w y = c) := by
            ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hyx : y = x
            · subst hyx; simp
            · simp [hyx]
          have hxnot : x ∉ Finset.univ.filter (fun y : Torus l => w y = c) := by simp [hwx_ne]
          rw [hfilt, Finset.card_insert_of_notMem hxnot]
        · by_cases hca : c = w x
          · subst hca
            simp only [hcb, ite_false, ite_true]
            have hfilt : Finset.univ.filter (fun y : Torus l => Function.update w x b y = w x) =
                (Finset.univ.filter fun y : Torus l => w y = w x).erase x := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              by_cases hyx : y = x
              · subst hyx; simp [Ne.symm hcb]
              · simp [hyx]
            rw [hfilt, Finset.card_erase_of_mem (by simp)]
          · simp only [hcb, hca, ite_false]
            congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hyx : y = x
            · subst hyx; simp [Ne.symm hcb, Ne.symm hca]
            · simp [Function.update_of_ne hyx]
      have hrel_c := hrel c
      rw [hc_upd] at hrel_c
      have hne_ab : a ≠ b := ne_of_lt hab
      by_cases hca : c = a
      · subst hca
        have hpos_a : 1 ≤ colorCount w c :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
        simp only [f', hne_ab, hx, ite_true, ite_false] at hrel_c ⊢
        omega
      · by_cases hcb : c = b
        · subst hcb
          have hwx_ne : w x ≠ c := by rw [hx]; exact hne_ab
          simp only [f', Ne.symm hne_ab, hwx_ne, ite_true, ite_false] at hrel_c ⊢
          omega
        · have hwx_ne : c ≠ w x := by rw [hx]; exact hca
          simp only [f', hca, hcb, hwx_ne, ite_false] at hrel_c ⊢
          omega
    · rfl
  have hf'₂ : ∀ i : Fin N, 2 ≤ i.val → (f' i).1 = 0 := by
    intro i hi
    have hb : b.val < 2 := by
      by_contra! h
      have hb0 := hf₂ b h
      omega
    have hia : i ≠ a := by omega
    have hib : i ≠ b := by omega
    simpa [f', hia, hib] using hf₂ i hi
  have hf'_mem : f' ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'₂, wv, hT_ne, hwvH, hwvK, hwv_W⟩
  have hscore_le := hf_max f' hf'_mem
  have hscore_gt : score f_max < score f' := by
    dsimp only [score]
    have hpow_lt : (N + 1) ^ (N - 1 - b.1) < (N + 1) ^ (N - 1 - a.1) := by
      apply Nat.pow_lt_pow_right (by omega)
      have := a.2; have := b.2; omega
    have hsplit : ∀ g : Fin N → Fin (N + 1),
        ∑ c : Fin N, (g c).1 * (N + 1) ^ (N - 1 - c.1) =
        (g a).1 * (N + 1) ^ (N - 1 - a.1) + (g b).1 * (N + 1) ^ (N - 1 - b.1) +
        ∑ c ∈ (Finset.univ.erase a).erase b, (g c).1 * (N + 1) ^ (N - 1 - c.1) := by
      intro g
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨(ne_of_lt hab).symm, Finset.mem_univ b⟩)]
      ring
    rw [hsplit f_max, hsplit f']
    have hrest : ∑ c ∈ (Finset.univ.erase a).erase b, (f' c).1 * (N + 1) ^ (N - 1 - c.1) =
        ∑ c ∈ (Finset.univ.erase a).erase b, (f_max c).1 * (N + 1) ^ (N - 1 - c.1) := by
      apply Finset.sum_congr rfl; intro c hc
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [f', hca, hcb]
    rw [hrest]
    have hfa' : (f' a).1 = (f_max a).1 + 1 := by simp [f']
    have hfb' : (f' b).1 = (f_max b).1 - 1 := by simp [f', (ne_of_lt hab).symm]
    rw [hfa', hfb']
    have hsub_mul : ((f_max b).1 - 1) * (N + 1) ^ (N - 1 - b.1) + (N + 1) ^ (N - 1 - b.1) =
        (f_max b).1 * (N + 1) ^ (N - 1 - b.1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hfb_pos]
    nlinarith
  omega

variable (ratioProof : ∀ (l : ℕ)
    {v : ESpace (Word (Torus l) ((l + 3) ^ 3))} {nu : Fin ((l + 3) ^ 3) → ℕ}
    (_hv_top : IsTopVec (Torus l) ((l + 3) ^ 3) v nu) (_hv_ne : v ≠ 0) (_hnu : ∀ i, 2 ≤ i.val → nu i = 0),
    (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(6 : ℝ) / 13)) *
      ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ)) *
        inner ℝ v (KFullOp l v) ≤ inner ℝ v (HPermOp l v))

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

include ratioProof

private lemma word_operator_comparison_subspace (l : ℕ) :
    ∀ (d : ℕ) (S : Submodule ℝ (ESpace (Word (Torus l) ((l + 3) ^ 3)))),
      Module.finrank ℝ S = d →
      (∀ u ∈ S, HPermOp l u ∈ S) →
      (∀ u ∈ S, KFullOp l u ∈ S) →
      S ≤ twoWordSpace (Torus l) ((l + 3) ^ 3) →
      ∀ u ∈ S,
        (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(6 : ℝ) / 13)) *
          ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ)) *
            inner ℝ u (KFullOp l u) ≤ inner ℝ u (HPermOp l u) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro S hdim hH_inv hK_inv hS₂ u huS
    let α : ℝ := (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(6 : ℝ) / 13)) *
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
        obtain ⟨v, nu, hv_ne, hvH, hvK, hv_top, hnu⟩ :=
          exists_topVec_in_joint_eigenspace_two l μ κ he₀_val_ne he₀_H he₀_K (hS₂ he₀_S)
        have hrat := ratioProof l hv_top hv_ne hnu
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
      have hw_ih := ih (Module.finrank ℝ S') hdim_lt S' rfl hS'_H_inv hS'_K_inv (le_trans inf_le_left hS₂) w hw_S'
      rw [hH_decomp, hK_decomp]
      have h1 : α * (c ^ 2 * κ * ‖e₀.1‖ ^ 2) ≤ c ^ 2 * μ * ‖e₀.1‖ ^ 2 := by
        have hnn : 0 ≤ c ^ 2 * ‖e₀.1‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        have h2 := mul_le_mul_of_nonneg_right hακ_le_μ hnn
        linarith
      dsimp only [α] at h1
      linarith

theorem word_operator_comparison (l : ℕ) (v : ESpace (Word (Torus l) ((l + 3) ^ 3)))
    (h2 : ∀ w, v.ofLp w ≠ 0 → ∀ x, (w x).val < 2) :
    (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(6 : ℝ) / 13)) *
      ((1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ)) *
        inner ℝ v (KFullOp l v) ≤ inner ℝ v (HPermOp l v) := by
  let S := twoWordSpace (Torus l) ((l + 3) ^ 3)
  have hH : ∀ u ∈ S, HPermOp l u ∈ S := by
    intro u hu
    simp only [HPermOp, LinearMap.sum_apply]
    exact S.sum_mem fun e _ => swapFormOp_twoWordSpace _ _ _ u hu
  have hK : ∀ u ∈ S, KFullOp l u ∈ S := by
    intro u hu
    simp only [KFullOp, LinearMap.sum_apply]
    exact S.sum_mem fun x _ => S.sum_mem fun y _ => swapFormOp_twoWordSpace _ _ _ u hu
  have hv : v ∈ S := by
    intro w hw
    by_contra h
    exact hw (h2 w h)
  exact word_operator_comparison_subspace ratioProof l
    (Module.finrank ℝ S) S rfl hH hK le_rfl v hv

end SpectralLifting


section SubsetRestriction

private lemma subset_word_lift {X : Type} [DecidableEq X] [Fintype X]
    (N : ℕ) (hN : 1 < N) (p : ℕ) (f : Finset X → ℝ) :
    ∃ v : ESpace (Word X N),
      (∀ w, v.ofLp w ≠ 0 → ∀ x, (w x).val < 2) ∧
      ∀ x y : X, (∑ B ∈ (univ : Finset X).powersetCard p,
        (f (B.image (Equiv.swap x y)) - f B)^2) =
          4 * hForm (wordAction X N) x y v.ofLp := by
  classical
  let A := (univ : Finset X).powersetCard p
  let enc : Finset X → Word X N := fun s i =>
    if i ∈ s then ⟨1, hN⟩ else ⟨0, Nat.zero_lt_of_lt hN⟩
  let dec : Word X N → Finset X := fun w => univ.filter (fun i => (w i).val = 1)
  have decode : Function.LeftInverse dec enc := by
    intro s
    ext i
    by_cases hi : i ∈ s <;> simp [enc, dec, hi]
  let W := A.image enc
  let v : ESpace (Word X N) := toE (fun w => if w ∈ W then f (dec w) else 0)
  have hzero (w : Word X N) (hw : w ∉ W) : v.ofLp w = 0 := by simp [v, toE, hw]
  have hval (s : Finset X) (hs : s ∈ A) : v.ofLp (enc s) = f s := by
    change (if enc s ∈ W then f (dec (enc s)) else 0) = f s
    simp [show enc s ∈ W from mem_image_of_mem enc hs, decode s]
  refine ⟨v, ?_, ?_⟩
  · intro w hw i
    have hmem : w ∈ W := Classical.byContradiction fun hn => hw (hzero w hn)
    obtain ⟨s, _, rfl⟩ := mem_image.mp hmem
    by_cases hi : i ∈ s <;> simp [enc, hi]
  intro x y
  let τ := Equiv.swap x y
  let T : Word X N → Word X N := fun w i => w (τ i)
  have hswap (s : Finset X) : T (enc s) = enc (s.image τ) := by
    funext i
    have hi : i ∈ s.image τ ↔ τ i ∈ s := by
      constructor
      · intro hi
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        simpa [τ] using hj
      · intro hi
        exact mem_image.mpr ⟨τ i, hi, by simp [τ]⟩
    simp only [T, enc, hi]
  have hclosed (s : Finset X) (hs : s ∈ A) : s.image τ ∈ A := by
    simpa [A, mem_powersetCard, card_image_of_injective _ τ.injective] using hs
  have houtside (w : Word X N) (hw : w ∉ W) : T w ∉ W := by
    intro ht
    obtain ⟨s, hs, he⟩ := mem_image.mp ht
    apply hw
    refine mem_image.mpr ⟨s.image τ, hclosed s hs, ?_⟩
    rw [← hswap, he]
    funext i
    simp [T, τ]
  unfold hForm wordAction
  dsimp only
  rw [Equiv.swap_inv, ← mul_assoc, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_mul]
  change (∑ B ∈ A, (f (B.image τ) - f B)^2) =
    ∑ w : Word X N, (v.ofLp (T w) - v.ofLp w)^2
  rw [← Finset.sum_subset (Finset.subset_univ W) (fun w _ hw => by
    rw [hzero _ (houtside w hw), hzero w hw, sub_self]; norm_num)]
  unfold W
  rw [Finset.sum_image decode.injective.injOn]
  apply Finset.sum_congr rfl
  intro s hs
  rw [hswap, hval _ (hclosed s hs), hval s hs]

theorem subset_comparison_from_word (l p : ℕ) (_hp : 2*p ≤ (l+3)^3)
    (f : Finset (Torus l) → ℝ) :
    let A := (univ : Finset (Torus l)).powersetCard p
    let D := fun x y : Torus l => ∑ B ∈ A, (f (B.image (Equiv.swap x y)) - f B)^2
    (1 - (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(6 : ℝ) / 13)) *
      (1 - Real.cos (2 * Real.pi / ((l : ℝ) + 3))) / (((l + 3) ^ 3 : ℕ) : ℝ) *
        (∑ x : Torus l, ∑ y : Torus l, D x y) ≤
      ∑ e : Torus l × Fin 3, D e.1 (edgeTip e.1 e.2) := by
  classical
  have hN : 1 < (l + 3)^3 := one_lt_pow₀ (by omega) (by decide)
  obtain ⟨v, hv, hD⟩ := subset_word_lift ((l+3)^3) hN p f
  have hword := word_operator_comparison topVec_spectral_ratio l v hv
  rw [inner_KFullOp_eq_sum_hForm, inner_HPermOp_eq_torusEnergy] at hword
  unfold torusEnergy at hword
  dsimp only
  simp_rw [hD, ← Finset.mul_sum]
  rw [mul_div_assoc, mul_left_comm _ (4 : ℝ)]
  exact mul_le_mul_of_nonneg_left hword (by norm_num)

end SubsetRestriction

end FerroPermCmp


theorem Conjectures.EdgePublic.FerroTwoColourFiniteSizeComparison : (by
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

let weight := fun {l : ℕ} (q : ℕ) (σ : Equiv.Perm (X l)) =>
 ∏ x, (q:ℝ)^((1:ℝ)/len σ x)

∃ C : ℝ, 0 < C ∧ ∀ l p : ℕ, 2*p ≤ V l →
 ∀ f : Finset (X l) → ℝ,
 let A := (Finset.univ : Finset (X l)).powersetCard p
 let D := fun x y : X l => ∑ B ∈ A,
  (f (B.image (Equiv.swap x y))-f B)^2
 (1-C*R l^(-(6:ℝ)/13))*gap l/(V l:ℝ)*(∑ x, ∑ y, D x y)
 ≤ ∑ e : E l, D e.1 (tip e))) := by
  refine ⟨30000, by norm_num, fun l p hp f => ?_⟩
  exact FerroPermCmp.subset_comparison_from_word l p hp f
