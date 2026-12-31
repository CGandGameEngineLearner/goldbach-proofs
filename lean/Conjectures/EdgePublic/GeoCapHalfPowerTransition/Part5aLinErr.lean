import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5aLinErrAux

/-!
# Stress Constant Bound, Mixed-Derivative Product Rule, and Tangential Linearization Error

This module completes the auxiliary operator estimates for §S8–§S10:
- Section 1: Smooth cutoff `tanIdCut`, uniform bound `|stressConst d N x s| ≤ C`, and cutoff
  difference `|stressOp R (tanId R) - stressOp W (tanId R)| ≤ C * N * W ^ (-a_exp)`.
- Section 2: `ptsDoubleOn_swap_vars` and the mixed-derivative bilinear product rule
  `mixed_iteratedFDeriv_bilin_rescaled`.
- Section 3: Support-localized mixed-derivative shell bound `ptsDoubleOn_mixed_shell_supp_bound`
  and the unified tangential linearization error double-integral bound `tanLinErr_double_bound`
  used by both (S9) and §S10 `first_var_bound`.
-/

noncomputable section

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy hiding Amb Ed S
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4cBallAndTraceless

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion

/-! ## Section 3: Support-Localized Mixed Shell Bound and Tangential Linearization Error -/

/-- Support-localized shell bound for kernels with separate mixed derivative bounds `D_a^i D_b^j H`. -/
lemma ptsDoubleOn_mixed_shell_supp_bound {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C_msh : ℝ, 1 ≤ C_msh ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {p C₁ C₂ : ℝ} (_ : 0 ≤ p) {E₁ E₂ : Set (Amb d)}
        (_ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
        (_ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T_supp r M_H : ℝ} (_ : 0 ≤ T_supp)
        (_ : 1 ≤ r) (_ : 8 * r ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (_ : 0 ≤ M_H)
        {H : Amb d → Amb d → ℝ}
        (_ : Continuous (Function.uncurry H))
        (_ : ∀ a : Amb d, H a a = 0)
        (_ : ∀ a b : Amb d, 2 * r < ‖a - b‖ → H a b = 0)
        (_ : ∀ y : S d, ∀ b : Amb d, T_supp < ‖(N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d) - x₀‖ →
          H ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)) b = 0)
        (_ : ∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun b' => H a' b'))
        (_ : ∀ b' : Amb d, ∀ j ≤ m, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b'))
        (_ : ∀ i ≤ m, ∀ j ≤ m, ∀ a b : Amb d, ‖a‖ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) →
          ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b) a‖ ≤
            M_H * r ^ (-(i : ℝ) - (j : ℝ))),
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ H| ≤
          C_msh * C₁ * C₂ * M_H * (max 1 (T_supp / r)) ^ d * r ^ (2 * ((d : ℝ) - p)) := by
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd m
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  set C_pair : ℝ := (2 ^ m : ℝ) ^ 2 * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
    ((8 : ℝ) ^ (2 * m)) * (8 : ℝ) ^ (2 * (d : ℝ))
  set C_msh : ℝ := max 1 (C_pk * (2 : ℝ) ^ d * C_pair)
  refine ⟨C_msh, le_max_left _ _, fun {N n₁ n₂} hN {pts₁ pts₂ p C₁ C₂} hp0 {E₁ E₂} hE₁ hE₂
      {x₀} hx₀ {T_supp r M_H} hT_nn hr1 h8r3R hM_H {H} hH_cont hH0 hH_supp hH_supp_a hH_b hH_a hH_bd => ?_⟩
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hR_pos : 0 < R := scaleR_pos hN
  have hr_pos : 0 < r := by linarith
  have hrR_le2 : r / R ≤ 2 := by rw [div_le_iff₀ hR_pos]; linarith
  set E_supp : Set (S d) := {y : S d | ‖R • (y : Amb d) - x₀‖ ≤ T_supp}
  obtain ⟨A_net, ζ, hA_mem, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
    hpou E_supp R (r / R) hR_pos (div_pos hr_pos hR_pos) hrR_le2
  have hrR_mul : (r / R) * R = r := div_mul_cancel₀ r hR_pos.ne'
  let η : S d → Amb d → ℝ := fun u b => stressChi (‖b - R • (u : Amb d)‖ / (4 * r))
  have hdecomp : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ H =
      ∑ u ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * η u b * H a b) := by
    rw [← ptsDoubleOn_finset_sum_cont hE₁.1 hE₂.1 A_net (fun u a b => ζ u a * η u b * H a b)
      (fun u _ => (((hζ_cd u).continuous.comp continuous_fst).mul
        (((radial_cutoff_contDiff (R • (u : Amb d)) (4 * r)).continuous).comp continuous_snd)).mul hH_cont)]
    refine ptsDoubleOn_congr (fun y₁ y₂ _ _ _ => ?_) hd
    by_cases hy₁ : y₁ ∈ E_supp
    · by_cases hdist : 2 * r < ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖
      · rw [hH_supp _ _ hdist]
        symm; exact Finset.sum_eq_zero fun u _ => by simp
      · push Not at hdist
        have hterm : ∀ u ∈ A_net, ζ u (R • (y₁ : Amb d)) * η u (R • (y₂ : Amb d)) * H (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
            ζ u (R • (y₁ : Amb d)) * H (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) := fun u _ => by
          by_cases hu : 2 * r < ‖R • (y₁ : Amb d) - R • (u : Amb d)‖
          · rw [hζ_supp u _ (by rwa [hrR_mul]), zero_mul, zero_mul]
          · push Not at hu
            have htri : ‖R • (y₂ : Amb d) - R • (u : Amb d)‖ ≤ 4 * r := by
              have h1 := norm_add_le (R • (y₂ : Amb d) - R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • (u : Amb d))
              rw [sub_add_sub_cancel, norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d))] at h1; linarith
            have hη1 : η u (R • (y₂ : Amb d)) = 1 :=
              stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr htri)
            rw [hη1, mul_one]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hζ_sum y₁ hy₁, one_mul]
    · have hgt : T_supp < ‖R • (y₁ : Amb d) - x₀‖ := lt_of_not_ge hy₁
      rw [hH_supp_a y₁ _ hgt]
      symm; exact Finset.sum_eq_zero fun u _ => by simp
  have hterm_bd : ∀ u ∈ A_net,
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * η u b * H a b)| ≤
        C_pair * C₁ * C₂ * M_H * r ^ (2 * ((d : ℝ) - p)) := fun u hu => by
    have hu_norm : ‖R • (u : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hζ_b : ∀ i ≤ m, ∀ a : Amb d, ‖iteratedFDeriv ℝ i (ζ u) a‖ ≤ (C_pou * (8 ^ m : ℝ)) * (8 * r) ^ (-(i : ℝ)) := fun i hi a => by
      refine (hζ_bd u hu i hi a).trans ?_
      rw [hrR_mul]
      have hpow : r ^ (-(i : ℝ)) = (8 : ℝ) ^ i * (8 * r) ^ (-(i : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hr_pos.le, ← Real.rpow_natCast (8 : ℝ) i, ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), (add_neg_cancel _), Real.rpow_zero, one_mul]
      rw [hpow]
      have h8le : (8 : ℝ) ^ i ≤ (8 ^ m : ℝ) := by exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ 8) hi
      calc C_pou * ((8 : ℝ) ^ i * (8 * r) ^ (-(i : ℝ)))
          = (C_pou * (8 : ℝ) ^ i) * (8 * r) ^ (-(i : ℝ)) := by ring
        _ ≤ (C_pou * (8 ^ m : ℝ)) * (8 * r) ^ (-(i : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8le (by linarith)) (by positivity)
    have hη_b : ∀ j ≤ m, ∀ b : Amb d, ‖iteratedFDeriv ℝ j (η u) b‖ ≤ (C_rad * (2 ^ m : ℝ)) * (8 * r) ^ (-(j : ℝ)) := fun j hj b => by
      refine (hrad (R • (u : Amb d)) (4 * r) (by positivity) j hj b).trans ?_
      have hpow : (4 * r) ^ (-(j : ℝ)) = (2 : ℝ) ^ j * (8 * r) ^ (-(j : ℝ)) := by
        rw [show (8 * r : ℝ) = 2 * (4 * r) by ring]
        conv_rhs => rw [Real.mul_rpow (by norm_num) (by positivity)]
        rw [← Real.rpow_natCast (2 : ℝ) j, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          (add_neg_cancel _), Real.rpow_zero, one_mul]
      rw [hpow]
      have h2le : (2 : ℝ) ^ j ≤ (2 ^ m : ℝ) := by exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hj
      calc C_rad * ((2 : ℝ) ^ j * (8 * r) ^ (-(j : ℝ)))
          = (C_rad * (2 : ℝ) ^ j) * (8 * r) ^ (-(j : ℝ)) := by ring
        _ ≤ (C_rad * (2 ^ m : ℝ)) * (8 * r) ^ (-(j : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le (by linarith)) (by positivity)
    have hH_b_loc : ∀ i ≤ m, ∀ j ≤ m, ∀ a b : Amb d, ‖a - R • (u : Amb d)‖ ≤ 2 * r → ‖b - R • (u : Amb d)‖ ≤ 8 * r →
        ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b) a‖ ≤
          (M_H * (8 : ℝ) ^ (2 * m)) * (8 * r) ^ (-(i : ℝ) - (j : ℝ)) := fun i hi j hj a b ha _ => by
      have ha2R : ‖a‖ ≤ 2 * R := by
        have h1 := norm_add_le (a - R • (u : Amb d)) (R • (u : Amb d))
        rw [sub_add_cancel, hu_norm] at h1; linarith
      refine (hH_bd i hi j hj a b ha2R).trans ?_
      have hpow : r ^ (-(i : ℝ) - (j : ℝ)) = (8 : ℝ) ^ (i + j) * (8 * r) ^ (-(i : ℝ) - (j : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hr_pos.le, ← Real.rpow_natCast (8 : ℝ) (i + j), ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), show ((i + j : ℕ) : ℝ) + (-(i : ℝ) - (j : ℝ)) = 0 by push_cast; ring,
          Real.rpow_zero, one_mul]
      rw [hpow]
      have h8le : (8 : ℝ) ^ (i + j) ≤ (8 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc M_H * ((8 : ℝ) ^ (i + j) * (8 * r) ^ (-(i : ℝ) - (j : ℝ)))
          = (M_H * (8 : ℝ) ^ (i + j)) * (8 * r) ^ (-(i : ℝ) - (j : ℝ)) := by ring
        _ ≤ (M_H * (8 : ℝ) ^ (2 * m)) * (8 * r) ^ (-(i : ℝ) - (j : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8le hM_H) (by positivity)
    have hpb := ptsDoubleOn_mixed_pair_bound hE₁ hE₂ hu_norm hu_norm (by linarith) h8r3R
      (by positivity : 0 ≤ 2 * r) (by linarith : 2 * r ≤ 8 * r)
      (by positivity) (by positivity) (by positivity)
      ((hζ_cd u).of_le (by simp)) ((radial_cutoff_contDiff _ _).of_le (by simp))
      (fun a ha => hζ_supp u a (by rw [hrR_mul]; exact ha))
      (fun b hb => stressChi_zero_of_two_le (by rw [le_div_iff₀ (by positivity)]; linarith))
      hζ_b hη_b hH_cont hH0 hH_b hH_a hH_b_loc
    refine hpb.trans ?_
    rw [Real.mul_rpow (by norm_num) hr_pos.le]
    have h8exp : (8 : ℝ) ^ (2 * ((d : ℝ) - p)) ≤ (8 : ℝ) ^ (2 * (d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hC1 : 0 ≤ C₁ := hE₁.2.1
    have hC2 : 0 ≤ C₂ := hE₂.2.1
    calc (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
            (M_H * (8 : ℝ) ^ (2 * m)) * ((8 : ℝ) ^ (2 * ((d : ℝ) - p)) * r ^ (2 * ((d : ℝ) - p)))
        ≤ (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
            (M_H * (8 : ℝ) ^ (2 * m)) * ((8 : ℝ) ^ (2 * (d : ℝ)) * r ^ (2 * ((d : ℝ) - p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h8exp (by positivity)) (by positivity)
      _ = C_pair * C₁ * C₂ * M_H * r ^ (2 * ((d : ℝ) - p)) := by dsimp only [C_pair]; ring
  have hcard : (A_net.card : ℝ) ≤ C_pk * (2 : ℝ) ^ d * (max 1 (T_supp / r)) ^ d := by
    let x0S : S d := ⟨R⁻¹ • x₀, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), hx₀, inv_mul_cancel₀ hR_pos.ne'])⟩
    set rad : ℝ := min 2 (max (r / R) (T_supp / R))
    have hrad_le2 : rad ≤ 2 := min_le_left _ _
    have hrR_le_rad : r / R ≤ rad := le_min hrR_le2 (le_max_left _ _)
    have hmem_ball : ∀ u ∈ A_net, ‖(u : Amb d) - (x0S : Amb d)‖ ≤ rad := fun u hu => by
      have h2 : ‖(u : Amb d) - (x0S : Amb d)‖ ≤ 2 := by
        have := norm_sub_le (u : Amb d) (x0S : Amb d)
        rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp x0S.2] at this; linarith
      have hT : ‖(u : Amb d) - (x0S : Amb d)‖ ≤ T_supp / R := by
        have h1 : ‖R • (u : Amb d) - x₀‖ ≤ T_supp := hA_mem u hu
        have heq : (u : Amb d) - (x0S : Amb d) = R⁻¹ • (R • (u : Amb d) - x₀) := by
          change (u : Amb d) - R⁻¹ • x₀ = _; rw [smul_sub, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 hR_pos.le
      exact le_min h2 (hT.trans (le_max_right _ _))
    have hpk_le := hpk x0S (r / R) rad A_net (div_pos hr_pos hR_pos) hrR_le2 hrR_le_rad hmem_ball hA_sep
    have hrat : rad / (r / R) ≤ max 1 (T_supp / r) := by
      have h1 : rad ≤ max (r / R) (T_supp / R) := min_le_right _ _
      calc rad / (r / R) ≤ max (r / R) (T_supp / R) / (r / R) := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ max 1 (T_supp / r) := by
            rw [div_le_iff₀ (div_pos hr_pos hR_pos)]
            refine max_le ?_ ?_
            · calc r / R = 1 * (r / R) := (one_mul _).symm
                _ ≤ max 1 (T_supp / r) * (r / R) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            · calc T_supp / R = (T_supp / r) * (r / R) := by field_simp [hr_pos.ne', hR_pos.ne']
                _ ≤ max 1 (T_supp / r) * (r / R) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h2 : rad / (r / R) ≤ 2 * max 1 (T_supp / r) := by linarith [le_max_left (1 : ℝ) (T_supp / r)]
    calc (A_net.card : ℝ) ≤ C_pk * (rad / (r / R)) ^ d := hpk_le
      _ ≤ C_pk * (2 * max 1 (T_supp / r)) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 d) hC_pk.le
      _ = C_pk * (2 : ℝ) ^ d * (max 1 (T_supp / r)) ^ d := by rw [mul_pow]; ring
  have hC1 : 0 ≤ C₁ := hE₁.2.1
  have hC2 : 0 ≤ C₂ := hE₂.2.1
  rw [hdecomp]
  calc |∑ u ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * η u b * H a b)|
      ≤ ∑ u ∈ A_net, |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * η u b * H a b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ A_net, (C_pair * C₁ * C₂ * M_H * r ^ (2 * ((d : ℝ) - p))) := Finset.sum_le_sum hterm_bd
    _ = (A_net.card : ℝ) * (C_pair * C₁ * C₂ * M_H * r ^ (2 * ((d : ℝ) - p))) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_pk * (2 : ℝ) ^ d * (max 1 (T_supp / r)) ^ d) * (C_pair * C₁ * C₂ * M_H * r ^ (2 * ((d : ℝ) - p))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (C_pk * (2 : ℝ) ^ d * C_pair) * C₁ * C₂ * M_H * (max 1 (T_supp / r)) ^ d * r ^ (2 * ((d : ℝ) - p)) := by ring
    _ ≤ C_msh * C₁ * C₂ * M_H * (max 1 (T_supp / r)) ^ d * r ^ (2 * ((d : ℝ) - p)) := by
        have hle : C_pk * (2 : ℝ) ^ d * C_pair ≤ C_msh := le_max_right _ _
        have hnn : 0 ≤ C₁ * C₂ * M_H * (max 1 (T_supp / r)) ^ d * r ^ (2 * ((d : ℝ) - p)) := by positivity
        nlinarith only [hle, hnn]

/-- Macroscopic POU bound for a single large shell `(3/8)*R < rk` of a mixed-smooth kernel `H`. -/
private lemma ptsDoubleOn_mixed_big_shell_pou_bound {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C_mbig : ℝ, 1 ≤ C_mbig ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {p C₁ C₂ : ℝ} (_ : 0 ≤ p) {E₁ E₂ : Set (Amb d)}
        (_ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
        (_ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {rk M_k : ℝ} (_ : 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) < 8 * rk) (_ : 0 ≤ M_k)
        {H : Amb d → Amb d → ℝ}
        (_ : Continuous (Function.uncurry H))
        (_ : ∀ a : Amb d, H a a = 0)
        (_ : ∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun b' => H a' b'))
        (_ : ∀ b' : Amb d, ∀ j ≤ m, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b'))
        (_ : ∀ i ≤ m, ∀ j ≤ m, ∀ a b : Amb d, ‖a‖ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) →
          ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b) a‖ ≤
            M_k * rk ^ (-(i : ℝ) - (j : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ H| ≤
          C_mbig * C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p)) := by
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd m
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  set C_pair : ℝ := (2 ^ m : ℝ) ^ 2 * (C_pou * (4 ^ m : ℝ)) ^ 2 * (16 / 3 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * (d : ℝ))
  set C_mbig : ℝ := max 1 ((C_pk * (5 : ℝ) ^ d) ^ 2 * C_pair)
  refine ⟨C_mbig, le_max_left _ _, fun {N n₁ n₂} hN {pts₁ pts₂ p C₁ C₂} hp0 {E₁ E₂} hE₁ hE₂
      {x₀} hx₀ {rk M_k} h3R_lt hMk {H} hH_cont hH0 hH_b hH_a hH_bd => ?_⟩
  intro R
  have hR_pos : 0 < R := scaleR_pos hN
  have hR_ge1 : 1 ≤ R := scaleR_ge_one hN
  have h2R_pos : 0 < 2 * R := by positivity
  have hrk_pos : 0 < rk := by linarith
  have hC1 : 0 ≤ C₁ := hE₁.2.1
  have hC2 : 0 ≤ C₂ := hE₂.2.1
  obtain ⟨A_net, ζ, _, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
    hpou Set.univ R (1 / 2) hR_pos (by norm_num) (by norm_num)
  have hcard_net : (A_net.card : ℝ) ≤ C_pk * (5 : ℝ) ^ d := by
    let x0S : S d := ⟨R⁻¹ • x₀, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), hx₀, inv_mul_cancel₀ hR_pos.ne'])⟩
    have hmem2 : ∀ u ∈ A_net, ‖(u : Amb d) - (x0S : Amb d)‖ ≤ 2 := fun u _ => by
      have := norm_sub_le (u : Amb d) (x0S : Amb d)
      rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp x0S.2] at this; linarith
    have hpk2 := hpk x0S (1 / 2) 2 A_net (by norm_num) (by norm_num) (by norm_num) hmem2 hA_sep
    refine hpk2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) / (1 / 2) ≤ 5) d) hC_pk.le)
  have hdecomp_uv : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ H =
      ∑ u ∈ A_net, ∑ v ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * ζ v b * H a b) := by
    have hinner : ∀ u ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * H a b) =
        ∑ v ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * ζ v b * H a b) := fun u _ => by
      rw [← ptsDoubleOn_finset_sum_cont hE₁.1 hE₂.1 A_net (fun v a b => ζ u a * ζ v b * H a b)
        (fun v _ => (((hζ_cd u).continuous.comp continuous_fst).mul ((hζ_cd v).continuous.comp continuous_snd)).mul hH_cont)]
      refine ptsDoubleOn_congr (fun y₁ y₂ _ _ _ => ?_) hd
      have hsum : (∑ v ∈ A_net, ζ u (R • (y₁ : Amb d)) * ζ v (R • (y₂ : Amb d)) * H (R • (y₁ : Amb d)) (R • (y₂ : Amb d))) =
          ζ u (R • (y₁ : Amb d)) * (∑ v ∈ A_net, ζ v (R • (y₂ : Amb d))) * H (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsum, hζ_sum y₂ (Set.mem_univ _), mul_one]
    rw [← Finset.sum_congr rfl hinner,
      ← ptsDoubleOn_finset_sum_cont hE₁.1 hE₂.1 A_net (fun u a b => ζ u a * H a b)
        (fun u _ => ((hζ_cd u).continuous.comp continuous_fst).mul hH_cont)]
    refine ptsDoubleOn_congr (fun y₁ y₂ _ _ _ => ?_) hd
    rw [← Finset.sum_mul, hζ_sum y₁ (Set.mem_univ _), one_mul]
  have hpair_uv : ∀ u ∈ A_net, ∀ v ∈ A_net,
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * ζ v b * H a b)| ≤
        C_pair * C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p)) := fun u hu v hv => by
    have hu_n : ‖R • (u : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp u.2, mul_one]
    have hv_n : ‖R • (v : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp v.2, mul_one]
    have hζ_b2 : ∀ w ∈ A_net, ∀ i ≤ m, ∀ a : Amb d,
        ‖iteratedFDeriv ℝ i (ζ w) a‖ ≤ (C_pou * (4 ^ m : ℝ)) * (2 * R) ^ (-(i : ℝ)) := fun w hw i hi a => by
      refine (hζ_bd w hw i hi a).trans ?_
      have hpow : ((1 / 2 : ℝ) * R) ^ (-(i : ℝ)) = (4 : ℝ) ^ i * (2 * R) ^ (-(i : ℝ)) := by
        rw [show (2 * R : ℝ) = 4 * ((1 / 2 : ℝ) * R) by ring]
        conv_rhs => rw [Real.mul_rpow (by norm_num) (by positivity)]
        rw [← Real.rpow_natCast (4 : ℝ) i, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4),
          (add_neg_cancel _), Real.rpow_zero, one_mul]
      rw [hpow]
      have h4le : (4 : ℝ) ^ i ≤ (4 ^ m : ℝ) := by exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ 4) hi
      calc C_pou * ((4 : ℝ) ^ i * (2 * R) ^ (-(i : ℝ)))
          = (C_pou * (4 : ℝ) ^ i) * (2 * R) ^ (-(i : ℝ)) := by ring
        _ ≤ (C_pou * (4 ^ m : ℝ)) * (2 * R) ^ (-(i : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4le (by linarith)) (by positivity)
    -- Use radius `R` (not `2 * R`) for `ptsDoubleOn_mixed_pair_bound` so `‖a - R•u‖ ≤ R` implies `‖a‖ ≤ 2 * R`!
    have hζ_bR : ∀ w ∈ A_net, ∀ i ≤ m, ∀ a : Amb d,
        ‖iteratedFDeriv ℝ i (ζ w) a‖ ≤ (C_pou * (4 ^ m : ℝ)) * R ^ (-(i : ℝ)) := fun w hw i hi a => by
      refine (hζ_bd w hw i hi a).trans ?_
      have hpow : ((1 / 2 : ℝ) * R) ^ (-(i : ℝ)) = (2 : ℝ) ^ i * R ^ (-(i : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hR_pos.le,
          show ((1 / 2 : ℝ) ^ (-(i : ℝ))) = (2 : ℝ) ^ i by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg, Real.rpow_natCast]]
      rw [hpow]
      have h2le : (2 : ℝ) ^ i ≤ (4 ^ m : ℝ) := by
        have h1 : (2 : ℝ) ^ i ≤ (4 : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
        exact h1.trans (by exact_mod_cast pow_le_pow_right₀ (by norm_num : 1 ≤ 4) hi)
      calc C_pou * ((2 : ℝ) ^ i * R ^ (-(i : ℝ)))
          = (C_pou * (2 : ℝ) ^ i) * R ^ (-(i : ℝ)) := by ring
        _ ≤ (C_pou * (4 ^ m : ℝ)) * R ^ (-(i : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le (by linarith)) (by positivity)
    have hH_bR : ∀ i ≤ m, ∀ j ≤ m, ∀ a b : Amb d, ‖a - R • (u : Amb d)‖ ≤ R → ‖b - R • (v : Amb d)‖ ≤ R →
        ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b) a‖ ≤
          (M_k * (16 / 3 : ℝ) ^ (2 * m)) * R ^ (-(i : ℝ) - (j : ℝ)) := fun i hi j hj a b ha _ => by
      have ha2R : ‖a‖ ≤ 2 * R := by
        have h1 := norm_add_le (a - R • (u : Amb d)) (R • (u : Amb d))
        rw [sub_add_cancel, hu_n] at h1; linarith
      refine (hH_bd i hi j hj a b ha2R).trans ?_
      have hl_le : rk ^ (-(i : ℝ) - (j : ℝ)) ≤ (16 / 3 : ℝ) ^ (2 * m) * R ^ (-(i : ℝ) - (j : ℝ)) := by
        have h3R_lt' : 3 * R < 8 * rk := h3R_lt
        have h1 := Real.rpow_le_rpow_of_nonpos (z := -(i : ℝ) - (j : ℝ))
          (by positivity : (0 : ℝ) < (3 / 8) * R)
          (by linarith only [h3R_lt'] : (3 / 8) * R ≤ rk)
          (by linarith only [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])
        rw [Real.mul_rpow (by norm_num) hR_pos.le,
          show ((3 / 8 : ℝ) ^ (-(i : ℝ) - (j : ℝ))) = (8 / 3 : ℝ) ^ (i + j) by
            rw [show -(i : ℝ) - (j : ℝ) = -((i + j : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), Real.rpow_natCast]; norm_num] at h1
        have h816 : (8 / 3 : ℝ) ^ (i + j) ≤ (16 / 3 : ℝ) ^ (2 * m) :=
          (pow_le_pow_left₀ (by norm_num) (by norm_num) (i + j)).trans (pow_le_pow_right₀ (by norm_num) (by omega))
        exact h1.trans (mul_le_mul_of_nonneg_right h816 (by positivity))
      exact (mul_le_mul_of_nonneg_left hl_le hMk).trans_eq (by ring)
    have hpb := ptsDoubleOn_mixed_pair_bound hE₁ hE₂ hu_n hv_n hR_ge1 (by linarith : R ≤ 3 * R)
      hR_pos.le le_rfl (by positivity) (by positivity) (by positivity)
      ((hζ_cd u).of_le (by simp)) ((hζ_cd v).of_le (by simp))
      (fun a ha => hζ_supp u a (show 2 * ((1 / 2 : ℝ) * R) < ‖a - R • (u : Amb d)‖ by linarith only [ha]))
      (fun b hb => hζ_supp v b (show 2 * ((1 / 2 : ℝ) * R) < ‖b - R • (v : Amb d)‖ by linarith only [hb]))
      (hζ_bR u hu) (hζ_bR v hv) hH_cont hH0 hH_b hH_a hH_bR
    refine hpb.trans ?_
    have h1le2 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (d : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
    calc (2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (4 ^ m : ℝ)) * (C_pou * (4 ^ m : ℝ)) *
            (M_k * (16 / 3 : ℝ) ^ (2 * m)) * R ^ (2 * ((d : ℝ) - p))
        = ((2 ^ m : ℝ) ^ 2 * (C_pou * (4 ^ m : ℝ)) ^ 2 * (16 / 3 : ℝ) ^ (2 * m)) * 1 *
            (C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p))) := by ring
      _ ≤ ((2 ^ m : ℝ) ^ 2 * (C_pou * (4 ^ m : ℝ)) ^ 2 * (16 / 3 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ (2 * (d : ℝ)) *
            (C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1le2 (by positivity)) (by positivity)
      _ = C_pair * C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p)) := by dsimp only [C_pair]; ring
  rw [hdecomp_uv]
  calc |∑ u ∈ A_net, ∑ v ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * ζ v b * H a b)|
      ≤ ∑ u ∈ A_net, |∑ v ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * ζ v b * H a b)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u ∈ A_net, ∑ v ∈ A_net, |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => ζ u a * ζ v b * H a b)| :=
        Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ A_net, ∑ _v ∈ A_net, (C_pair * C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p))) :=
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpair_uv u hu v hv
    _ = (A_net.card : ℝ) ^ 2 * (C_pair * C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p))) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C_pk * (5 : ℝ) ^ d) ^ 2 * (C_pair * C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_net 2) (by positivity)
    _ = ((C_pk * (5 : ℝ) ^ d) ^ 2 * C_pair) * C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p)) := by ring
    _ ≤ C_mbig * C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p)) := by
        have hle : (C_pk * (5 : ℝ) ^ d) ^ 2 * C_pair ≤ C_mbig := le_max_right _ _
        have hnn : 0 ≤ C₁ * C₂ * M_k * R ^ (2 * ((d : ℝ) - p)) := by positivity
        nlinarith only [hle, hnn]

/-- Support lemma: `tanLinErrKernel R v a b = 0` when `v = 0` outside `closedBall x₀ (3 * T)`,
`‖a - b‖ ≤ 2 * r`, and `‖a - x₀‖ > 3 * T + 2 * r`. -/
lemma tanLinErrKernel_eq_zero_of_far {d : ℕ} {R T r : ℝ} {x₀ : Amb d} {v : Amb d → Amb d}
    (hv_supp : ∀ y : Amb d, 3 * T < ‖y - x₀‖ → v y = 0)
    {a b : Amb d} (hab : ‖a - b‖ ≤ 2 * r) (ha : 3 * T + 2 * r < ‖a - x₀‖) :
    Part4bGeomOps.tanLinErrKernel R v a b = 0 := by
  have hopen : IsOpen {y : Amb d | 3 * T < ‖y - x₀‖} :=
    isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have hv_zero_on : ∀ z : Amb d, 3 * T < ‖z - x₀‖ →
      fderiv ℝ v z = 0 ∧ iteratedFDeriv ℝ 2 v z = 0 := fun z hz => by
    have hev : v =ᶠ[𝓝 z] fun _ => (0 : Amb d) :=
      Filter.eventually_of_mem (hopen.mem_nhds hz) fun y hy => hv_supp y hy
    exact ⟨by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : Amb d),
      by rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_const_zero_of_pos (by omega)]⟩
  have hr_nn : 0 ≤ r := by linarith [norm_nonneg (a - b)]
  have ha_gt : 3 * T < ‖a - x₀‖ := by linarith
  have hfd_a : fderiv ℝ v a = 0 := (hv_zero_on a ha_gt).1
  have hseg : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, iteratedFDeriv ℝ 2 v (a - τ • (a - b)) = 0 := fun τ hτ => by
    rw [Set.uIcc_of_le zero_le_one] at hτ
    have hgt : 3 * T < ‖(a - τ • (a - b)) - x₀‖ := by
      have htri := norm_add_le ((a - τ • (a - b)) - x₀) (τ • (a - b))
      rw [show (a - τ • (a - b)) - x₀ + τ • (a - b) = a - x₀ by abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1] at htri
      have hmul : τ * ‖a - b‖ ≤ 1 * (2 * r) := mul_le_mul hτ.2 hab (norm_nonneg _) zero_le_one
      linarith
    exact (hv_zero_on _ hgt).2
  unfold Part4bGeomOps.tanLinErrKernel; dsimp only
  rw [hfd_a, zero_apply, zero_apply, inner_zero_left, inner_zero_left,
    (add_zero _), (add_zero _),
    intervalIntegral.integral_congr fun τ hτ => by
      rw [hseg τ hτ, zero_apply, inner_zero_left, mul_zero],
    intervalIntegral.integral_zero, neg_zero]

/-- Shell mixed-derivative bound for `H_k(a, b) = (-s) * stressChi (‖a - b‖ / T) * rieszShellK (s + 2) r (a - b) * tanLinErrKernel R v a b`. -/
private lemma tanLinErr_shell_mixed_bounds {d : ℕ} (s : ℝ) (hs_pos : 0 < s) (m : ℕ) :
    ∃ C_lsh : ℝ, 1 ≤ C_lsh ∧
      ∀ {R T r B : ℝ} {v : Amb d → Amb d},
        0 < R → 1 ≤ T → T ≤ 3 * R → 1 ≤ r → r < 4 * T → 0 ≤ B →
        ContDiff ℝ ((2 * m + 2 : ℕ) : ℕ∞) v →
        (∀ l ≤ 2 * m + 2, ∀ y : Amb d, ‖iteratedFDeriv ℝ l v y‖ ≤ B * T ^ (1 - (l : ℝ))) →
        let H : Amb d → Amb d → ℝ := fun a b =>
          (-s) * stressChi (‖a - b‖ / T) * rieszShellK (s + 2) r (a - b) * Part4bGeomOps.tanLinErrKernel R v a b
        Continuous (Function.uncurry H) ∧
        (∀ a : Amb d, H a a = 0) ∧
        (∀ a b : Amb d, 2 * r < ‖a - b‖ → H a b = 0) ∧
        (∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun b' => H a' b')) ∧
        (∀ b' : Amb d, ∀ j ≤ m, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b')) ∧
        (∀ i ≤ m, ∀ j ≤ m, ∀ a b : Amb d, ‖a‖ ≤ 2 * R →
          ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b) a‖ ≤
            (C_lsh * B * (r ^ (1 - s) / T)) * r ^ (-(i : ℝ) - (j : ℝ))) := by
  obtain ⟨C_rsh, hC_rsh, hrsh⟩ := rieszShellK_iteratedFDeriv_bound (d := d) (s + 2) (2 * m)
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) (2 * m)
  obtain ⟨C_tle, hC_tle, htle⟩ := Part4bGeomOps.tanLinErrKernel_mixed_deriv_bounds (d := d) m
  set C_w : ℝ := s * (2 ^ (2 * m) : ℝ) * (C_rad * (8 : ℝ) ^ (2 * m)) * (C_rsh * (2 : ℝ) ^ (2 * m))
  set C_lsh : ℝ := max 1 ((2 ^ m : ℝ) ^ 2 * C_w * C_tle)
  refine ⟨C_lsh, le_max_left _ _, fun {R T r B v} hR hT1 hT3R hr1 hr4T hB hv_cd hv_bd => ?_⟩
  intro H
  have hr_pos : 0 < r := by linarith
  have hT_pos : 0 < T := by linarith
  let L_sub : Amb d × Amb d →L[ℝ] Amb d :=
    ContinuousLinearMap.fst ℝ (Amb d) (Amb d) - ContinuousLinearMap.snd ℝ (Amb d) (Amb d)
  have hL_sub_n : ‖L_sub‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun q => by
    change ‖q.1 - q.2‖ ≤ 2 * ‖q‖
    calc ‖q.1 - q.2‖ ≤ ‖q.1‖ + ‖q.2‖ := norm_sub_le _ _
      _ ≤ ‖q‖ + ‖q‖ := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * ‖q‖ := by ring
  let w : Amb d → Amb d → ℝ := fun a b => (-s) * stressChi (‖a - b‖ / T) * rieszShellK (s + 2) r (a - b)
  have hw_chi_cd : ContDiff ℝ ∞ (fun q : Amb d × Amb d => stressChi (‖q.1 - q.2‖ / T)) := by
    have heq : (fun q : Amb d × Amb d => stressChi (‖q.1 - q.2‖ / T)) =
        (fun y : Amb d => stressChi (‖y - (0 : Amb d)‖ / T)) ∘ fun q : Amb d × Amb d => q.1 - q.2 :=
      funext fun q => by simp
    rw [heq]; exact (radial_cutoff_contDiff (0 : Amb d) T).comp (contDiff_fst.sub contDiff_snd)
  have hw_rsh_cd : ContDiff ℝ ∞ (fun q : Amb d × Amb d => rieszShellK (s + 2) r (q.1 - q.2)) :=
    (rieszShellK_contDiff hr_pos).comp (contDiff_fst.sub contDiff_snd)
  have hw_cd : ContDiff ℝ ((2 * m : ℕ) : ℕ∞) (Function.uncurry w) :=
    ((contDiff_const.mul hw_chi_cd).mul hw_rsh_cd).of_le (WithTop.coe_le_coe.mpr le_top)
  have htle_all := htle hR hT1 hT3R hr_pos hr4T.le hB (a := 0) (b := 0) (by simp; linarith) (by simp; positivity) hv_cd hv_bd
  have hH_cont : Continuous (Function.uncurry H) := hw_cd.continuous.mul htle_all.1.continuous
  have hw_cd_on : ContDiffOn ℝ ((2 * m : ℕ) : ℕ∞) (Function.uncurry w) (Set.univ ×ˢ Set.univ) := by
    rw [Set.univ_prod_univ]; exact hw_cd.contDiffOn
  have hw_mixed_cd : (∀ a' : Amb d, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun b' => w a' b')) ∧
      (∀ b' : Amb d, ∀ j ≤ m, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun a' => iteratedFDeriv ℝ j (fun y => w a' y) b')) := by
    refine ⟨fun a' => contDiffOn_univ.mp (Part4bGeomOps.norm_iteratedFDeriv_mixed_le_joint isOpen_univ isOpen_univ
        hw_cd_on (Set.mem_univ a') (Set.mem_univ 0) (Nat.zero_le m) (Nat.zero_le m)).1,
      fun b' j hj => contDiffOn_univ.mp (Part4bGeomOps.norm_iteratedFDeriv_mixed_le_joint isOpen_univ isOpen_univ
        hw_cd_on (Set.mem_univ 0) (Set.mem_univ b') (Nat.zero_le m) hj).2.1⟩
  have hw_joint_bd : ∀ k ≤ 2 * m, ∀ q : Amb d × Amb d,
      ‖iteratedFDeriv ℝ k (Function.uncurry w) q‖ ≤ (C_w * r ^ (-(s + 2))) * r ^ (-(k : ℝ)) := fun k hk q => by
    have hchi_b : ∀ l ≤ 2 * m, ‖iteratedFDeriv ℝ l (fun p : Amb d × Amb d => stressChi (‖p.1 - p.2‖ / T)) q‖ ≤
        (C_rad * (8 : ℝ) ^ (2 * m)) * r ^ (-(l : ℝ)) := fun l hl => by
      have h1 := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open isOpen_univ
        (radial_cutoff_contDiff (0 : Amb d) T).contDiffOn L_sub hL_sub_n (x := q) (Set.mem_univ (q.1 - q.2)) (k := l) (by simp)
      have heq : (fun y : Amb d => stressChi (‖y - (0 : Amb d)‖ / T)) ∘ L_sub =
          fun p : Amb d × Amb d => stressChi (‖p.1 - p.2‖ / T) := funext fun p => by
        change stressChi (‖(p.1 - p.2) - 0‖ / T) = _; simp
      rw [heq] at h1
      have h2 := hrad 0 T hT_pos l hl (q.1 - q.2)
      have h2' : ‖iteratedFDeriv ℝ l (fun y : Amb d => stressChi (‖y - (0 : Amb d)‖ / T)) (L_sub q)‖ ≤ C_rad * T ^ (-(l : ℝ)) := by
        change ‖iteratedFDeriv ℝ l (fun y : Amb d => stressChi (‖y - (0 : Amb d)‖ / T)) (q.1 - q.2)‖ ≤ _; exact h2
      have hpow : T ^ (-(l : ℝ)) ≤ (4 : ℝ) ^ l * r ^ (-(l : ℝ)) := by
        have hle := Real.rpow_le_rpow_of_nonpos hr_pos hr4T.le (neg_nonpos.mpr (Nat.cast_nonneg l))
        rw [Real.mul_rpow (by norm_num) hT_pos.le] at hle
        calc T ^ (-(l : ℝ)) = (4 : ℝ) ^ l * ((4 : ℝ) ^ (-(l : ℝ)) * T ^ (-(l : ℝ))) := by
              rw [← Real.rpow_natCast (4 : ℝ) l, ← mul_assoc, ← Real.rpow_add (by norm_num), (add_neg_cancel _), Real.rpow_zero, one_mul]
          _ ≤ (4 : ℝ) ^ l * r ^ (-(l : ℝ)) := mul_le_mul_of_nonneg_left hle (by positivity)
      have h8le : (8 : ℝ) ^ l ≤ (8 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) hl
      calc ‖iteratedFDeriv ℝ l (fun p : Amb d × Amb d => stressChi (‖p.1 - p.2‖ / T)) q‖
          ≤ (C_rad * T ^ (-(l : ℝ))) * (2 : ℝ) ^ l := h1.trans (mul_le_mul_of_nonneg_right h2' (by positivity))
        _ ≤ (C_rad * ((4 : ℝ) ^ l * r ^ (-(l : ℝ)))) * (2 : ℝ) ^ l :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith)) (by positivity)
        _ = C_rad * (8 : ℝ) ^ l * r ^ (-(l : ℝ)) := by
            rw [show (8 : ℝ) ^ l = (4 : ℝ) ^ l * (2 : ℝ) ^ l by rw [← mul_pow]; norm_num]; ring
        _ ≤ (C_rad * (8 : ℝ) ^ (2 * m)) * r ^ (-(l : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8le (by linarith)) (by positivity)
    have hrsh_b : ∀ l ≤ 2 * m, ‖iteratedFDeriv ℝ l (fun p : Amb d × Amb d => rieszShellK (s + 2) r (p.1 - p.2)) q‖ ≤
        (C_rsh * (2 : ℝ) ^ (2 * m) * r ^ (-(s + 2))) * r ^ (-(l : ℝ)) := fun l hl => by
      have h1 := Part4bGeomOps.norm_iteratedFDeriv_comp_clm_le_of_open isOpen_univ
        (rieszShellK_contDiff (d := d) (s := s + 2) hr_pos).contDiffOn L_sub hL_sub_n (x := q) (Set.mem_univ (q.1 - q.2)) (k := l) (by simp)
      have h2 := hrsh hr_pos l hl (q.1 - q.2)
      change ‖iteratedFDeriv ℝ l (rieszShellK (d := d) (s + 2) r ∘ L_sub) q‖ ≤ _
      calc ‖iteratedFDeriv ℝ l (rieszShellK (d := d) (s + 2) r ∘ L_sub) q‖
          ≤ (C_rsh * r ^ (-(s + 2)) * r ^ (-(l : ℝ))) * (2 : ℝ) ^ l :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
        _ ≤ (C_rsh * r ^ (-(s + 2)) * r ^ (-(l : ℝ))) * (2 : ℝ) ^ (2 * m) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) (by positivity)
        _ = (C_rsh * (2 : ℝ) ^ (2 * m) * r ^ (-(s + 2))) * r ^ (-(l : ℝ)) := by ring
    have hm1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u =>
      ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg u)) fun v => by rw [one_mul]; simp [Real.norm_eq_abs]
    have hbil := Part4bGeomOps.norm_iteratedFDerivWithin_bilin_rescaled (ContinuousLinearMap.mul ℝ ℝ) isOpen_univ
      (Set.mem_univ q) hr_pos (by positivity) (by positivity)
      (hw_chi_cd.of_le (WithTop.coe_le_coe.mpr (le_top : ((2 * m : ℕ) : ℕ∞) ≤ ⊤))).contDiffOn
      (hw_rsh_cd.of_le (WithTop.coe_le_coe.mpr (le_top : ((2 * m : ℕ) : ℕ∞) ≤ ⊤))).contDiffOn hchi_b hrsh_b hk
    have hsm_eq : Function.uncurry w = fun p : Amb d × Amb d => (-s) • (stressChi (‖p.1 - p.2‖ / T) * rieszShellK (s + 2) r (p.1 - p.2)) :=
      funext fun p => by dsimp only [Function.uncurry, w, smul_eq_mul]; ring
    rw [hsm_eq, iteratedFDeriv_const_smul_apply' (((hw_chi_cd.mul hw_rsh_cd).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt),
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]
    calc s * ‖iteratedFDeriv ℝ k (fun p => stressChi (‖p.1 - p.2‖ / T) * rieszShellK (s + 2) r (p.1 - p.2)) q‖
        ≤ s * ((‖ContinuousLinearMap.mul ℝ ℝ‖ * (2 ^ (2 * m) : ℝ) * (C_rad * (8 : ℝ) ^ (2 * m)) *
            (C_rsh * (2 : ℝ) ^ (2 * m) * r ^ (-(s + 2)))) * r ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left hbil hs_pos.le
      _ ≤ s * ((1 * (2 ^ (2 * m) : ℝ) * (C_rad * (8 : ℝ) ^ (2 * m)) *
            (C_rsh * (2 : ℝ) ^ (2 * m) * r ^ (-(s + 2)))) * r ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 (by positivity)) (by positivity)) (by positivity))
            (by positivity)) hs_pos.le
      _ = (C_w * r ^ (-(s + 2))) * r ^ (-(k : ℝ)) := by dsimp only [C_w]; ring
  have hw_mixed_bd : ∀ a b : Amb d, ∀ i ≤ m, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ i (fun a' => iteratedFDeriv ℝ j (fun y => w a' y) b) a‖ ≤
        (C_w * r ^ (-(s + 2))) * r ^ (-(i : ℝ) - (j : ℝ)) := fun a b i hi j hj => by
    have h1 := (Part4bGeomOps.norm_iteratedFDeriv_mixed_le_joint isOpen_univ isOpen_univ
      hw_cd_on (Set.mem_univ a) (Set.mem_univ b) hi hj).2.2
    refine h1.trans ?_
    have h2 := hw_joint_bd (i + j) (by omega) (a, b)
    rwa [show -((i + j : ℕ) : ℝ) = -(i : ℝ) - (j : ℝ) by push_cast; ring] at h2
  have hmul_cd := mixed_iteratedFDeriv_mul_rescaled m hr_pos (Mf := C_w * r ^ (-(s + 2)))
    (Mg := C_tle * B * (r / T) * r ^ (2 : ℝ)) (by positivity) (by positivity)
    hw_mixed_cd.1 htle_all.2.1 hw_mixed_cd.2 htle_all.2.2.1 (a := 0) (b := 0)
    (hw_mixed_bd 0 0) (fun i hi j hj => by
      have h1 := htle_all.2.2.2 i hi j hj
      have hpow : r ^ (2 - (i : ℝ) - (j : ℝ)) = r ^ (2 : ℝ) * r ^ (-(i : ℝ) - (j : ℝ)) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      rw [hpow] at h1; exact h1.trans_eq (by ring))
  refine ⟨hH_cont,
    fun a => by dsimp only [H]; rw [sub_self, rieszShellK_supp hr_pos (Or.inl (by simp; linarith)), mul_zero, zero_mul],
    fun a b hab => by dsimp only [H]; rw [rieszShellK_supp hr_pos (Or.inr hab.le), mul_zero, zero_mul],
    hmul_cd.1, hmul_cd.2.1, fun i hi j hj a b ha2R => ?_⟩
  by_cases hfar : 2 * r < ‖a - b‖
  · have hev : (fun a' => iteratedFDeriv ℝ j (fun y => H a' y) b) =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).mem_nhds hfar] with a' ha'
      have hev_b : (fun y => H a' y) =ᶠ[𝓝 b] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp (continuous_const.sub continuous_id))).mem_nhds ha'] with b' hb'
        dsimp only [H]; rw [rieszShellK_supp hr_pos (Or.inr (show 2 * r ≤ ‖a' - b'‖ from hb'.le)), mul_zero, zero_mul]
      rw [(hev_b.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => ext v; simp
      | succ j' => exact iteratedFDeriv_const_zero_of_pos (Nat.succ_pos j') (0 : ℝ) b
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    cases i with
    | zero => simp; positivity
    | succ i' =>
        rw [iteratedFDeriv_const_zero_of_pos (Nat.succ_pos i')
          (0 : ContinuousMultilinearMap ℝ (fun _ : Fin j => Amb d) ℝ) a, norm_zero]
        positivity
  · push Not at hfar
    have htle_ab := (htle hR hT1 hT3R hr_pos hr4T.le hB ha2R (by linarith : ‖a - b‖ ≤ 4 * r) hv_cd hv_bd).2.2.2
    have htle_b : ∀ r' ≤ m, ∀ q' ≤ m,
        ‖iteratedFDeriv ℝ r' (fun a' => iteratedFDeriv ℝ q' (fun y => Part4bGeomOps.tanLinErrKernel R v a' y) b) a‖ ≤
          (C_tle * B * (r / T) * r ^ (2 : ℝ)) * r ^ (-(r' : ℝ) - (q' : ℝ)) := fun r' hr' q' hq' => by
      have h1 := htle_ab r' hr' q' hq'
      have hpow : r ^ (2 - (r' : ℝ) - (q' : ℝ)) = r ^ (2 : ℝ) * r ^ (-(r' : ℝ) - (q' : ℝ)) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      rw [hpow] at h1; exact h1.trans_eq (by ring)
    have hres := (mixed_iteratedFDeriv_mul_rescaled m hr_pos (by positivity) (by positivity)
      hw_mixed_cd.1 htle_all.2.1 hw_mixed_cd.2 htle_all.2.2.1 (a := a) (b := b) (hw_mixed_bd a b) htle_b).2.2 i hi j hj
    have hpow_s : r ^ (-(s + 2)) * (r / T * r ^ (2 : ℝ)) = r ^ (1 - s) / T := by
      have h1 : r ^ (-(s + 2)) * (r * r ^ (2 : ℝ)) = r ^ (1 - s) := by
        calc r ^ (-(s + 2)) * (r * r ^ (2 : ℝ))
            = r ^ (-(s + 2)) * (r ^ (1 : ℝ) * r ^ (2 : ℝ)) := by rw [Real.rpow_one]
          _ = r ^ (-(s + 2) + (1 + 2)) := by rw [← Real.rpow_add hr_pos, ← Real.rpow_add hr_pos]
          _ = r ^ (1 - s) := by congr 1; ring
      calc r ^ (-(s + 2)) * (r / T * r ^ (2 : ℝ)) = (r ^ (-(s + 2)) * (r * r ^ (2 : ℝ))) / T := by ring
        _ = r ^ (1 - s) / T := by rw [h1]
    refine hres.trans ?_
    calc ((2 ^ m : ℝ) ^ 2 * (C_w * r ^ (-(s + 2))) * (C_tle * B * (r / T) * r ^ (2 : ℝ))) * r ^ (-(i : ℝ) - (j : ℝ))
        = ((2 ^ m : ℝ) ^ 2 * C_w * C_tle) * B * (r ^ (-(s + 2)) * (r / T * r ^ (2 : ℝ))) * r ^ (-(i : ℝ) - (j : ℝ)) := by ring
      _ = ((2 ^ m : ℝ) ^ 2 * C_w * C_tle) * B * (r ^ (1 - s) / T) * r ^ (-(i : ℝ) - (j : ℝ)) := by rw [hpow_s]
      _ ≤ (C_lsh * B * (r ^ (1 - s) / T)) * r ^ (-(i : ℝ) - (j : ℝ)) := by
          have hle : (2 ^ m : ℝ) ^ 2 * C_w * C_tle ≤ C_lsh := le_max_right _ _
          have hnn : 0 ≤ B * (r ^ (1 - s) / T) * r ^ (-(i : ℝ) - (j : ℝ)) := by positivity
          nlinarith only [hle, hnn]

/-- Pointwise short-range domination of `K_sh` for `tanLinErr_double_bound`. -/
private lemma tanLinErr_K_sh_dom {d : ℕ} {s R T B : ℝ} {v : Amb d → Amb d}
    (hs_pos : 0 < s) (hR_ge1 : 1 ≤ R) (hT1 : 1 ≤ T) (hT3R : T ≤ 3 * R) (hB : 0 ≤ B)
    (hv1_bd : ∀ y : Amb d, ‖iteratedFDeriv ℝ 1 v y‖ ≤ B)
    (hv2_bd : ∀ y : Amb d, ‖iteratedFDeriv ℝ 2 v y‖ ≤ B * T⁻¹)
    {a b : Amb d} (ha2R : ‖a‖ ≤ 2 * R) :
    |stressChi (‖a - b‖ / T) * stressChi ‖a - b‖ * (-s) * ‖a - b‖ ^ (-s - 2) *
      Part4bGeomOps.tanLinErrKernel R v a b| ≤
      (686 * s * B * T⁻¹) * shortRieszK s (a - b) := by
  have hR_pos : 0 < R := by linarith
  have hT_pos : 0 < T := by linarith
  by_cases h2 : 2 ≤ ‖a - b‖
  · dsimp only [shortRieszK]
    rw [stressChi_zero_of_two_le h2, mul_zero, zero_mul, zero_mul, zero_mul, abs_zero, zero_mul, mul_zero]
  · push Not at h2
    by_cases hab : a = b
    · subst hab
      have h0 : Part4bGeomOps.tanLinErrKernel R v a a = 0 := by
        unfold Part4bGeomOps.tanLinErrKernel; simp
      rw [h0, mul_zero, abs_zero]
      dsimp only [shortRieszK]
      exact mul_nonneg (by positivity) (mul_nonneg (stressChi_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
    · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hpt := Part4bGeomOps.tanLinErrKernel_pointwise_le hR_pos hT1 hT3R hB ha2R
        (by linarith : ‖a - b‖ ≤ 48 * R) (hv1_bd a) hv2_bd
      have hpow : ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 3 = ‖a - b‖ * ‖a - b‖ ^ (-s) := by
        calc ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 3
            = ‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
          _ = ‖a - b‖ ^ (1 + -s) := by rw [← Real.rpow_add hpos]; congr 1; ring
          _ = ‖a - b‖ * ‖a - b‖ ^ (-s) := by rw [Real.rpow_add hpos, Real.rpow_one]
      dsimp only [shortRieszK]
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (stressChi_nonneg _),
        abs_of_nonneg (stressChi_nonneg _), abs_neg, abs_of_pos hs_pos,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (a - b)) (-s - 2))]
      have hnn1 : 0 ≤ 1 * stressChi ‖a - b‖ * s * ‖a - b‖ ^ (-s - 2) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (stressChi_nonneg _)) hs_pos.le)
          (Real.rpow_nonneg (norm_nonneg (a - b)) (-s - 2))
      have hnn2 : 0 ≤ stressChi ‖a - b‖ * ‖a - b‖ ^ (-s) :=
        mul_nonneg (stressChi_nonneg _) (Real.rpow_nonneg (norm_nonneg (a - b)) (-s))
      calc stressChi (‖a - b‖ / T) * stressChi ‖a - b‖ * s * ‖a - b‖ ^ (-s - 2) * |Part4bGeomOps.tanLinErrKernel R v a b|
          ≤ 1 * stressChi ‖a - b‖ * s * ‖a - b‖ ^ (-s - 2) * (343 * B * T⁻¹ * ‖a - b‖ ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (stressChi_le_one _) (stressChi_nonneg _)) hs_pos.le) (Real.rpow_nonneg (norm_nonneg (a - b)) (-s - 2)))
              hpt (abs_nonneg _) hnn1
        _ = 343 * s * B * T⁻¹ * stressChi ‖a - b‖ * (‖a - b‖ ^ (-s - 2) * ‖a - b‖ ^ 3) := by ring
        _ = 343 * s * B * T⁻¹ * ‖a - b‖ * (stressChi ‖a - b‖ * ‖a - b‖ ^ (-s)) := by rw [hpow]; ring
        _ ≤ (686 * s * B * T⁻¹) * (stressChi ‖a - b‖ * ‖a - b‖ ^ (-s)) :=
            mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ 343 * s * B * T⁻¹ by positivity]) hnn2

/-- Dyadic telescoping decomposition for `tanLinErr_double_bound`. -/
private lemma tanLinErr_double_decomp {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → S d} {s T B : ℝ} (hs_pos : 0 < s) (hsd : s < (d : ℝ))
    (hT1 : 1 ≤ T) (hT3R : T ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (hB : 0 ≤ B)
    {E₁ E₂ : Set (Amb d)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {v : Amb d → Amb d} (htle_cont : Continuous (Function.uncurry (Part4bGeomOps.tanLinErrKernel ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) v)))
    (hv1_bd : ∀ y : Amb d, ‖iteratedFDeriv ℝ 1 v y‖ ≤ B)
    (hv2_bd : ∀ y : Amb d, ‖iteratedFDeriv ℝ 2 v y‖ ≤ B * T⁻¹) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let K_lin : ℕ := Nat.clog 2 (Nat.ceil (4 * T))
    let K_sh_tr : Amb d → Amb d → ℝ := fun a b =>
      if ‖a‖ ≤ 2 * R ∧ ‖b‖ ≤ 2 * R then
        stressChi (‖a - b‖ / T) * stressChi ‖a - b‖ * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b
      else 0
    let K_shell : ℕ → Amb d → Amb d → ℝ := fun k a b =>
      (-s) * stressChi (‖a - b‖ / T) * rieszShellK (s + 2) ((2 : ℝ) ^ (k + 1)) (a - b) * Part4bGeomOps.tanLinErrKernel R v a b
    ptsDoubleOn d N N N x x E₁ E₂ (fun a b =>
        stressChi (‖a - b‖ / T) * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b) =
      ptsDoubleOn d N N N x x E₁ E₂ K_sh_tr +
      ∑ k ∈ Finset.range K_lin, ptsDoubleOn d N N N x x E₁ E₂ (K_shell k) := by
  intro R K_lin K_sh_tr K_shell
  have hR_pos : 0 < R := scaleR_pos hN
  have hR_ge1 : 1 ≤ R := scaleR_ge_one hN
  have hT_pos : 0 < T := by linarith
  have h2K_ge : 4 * T ≤ (2 : ℝ) ^ K_lin := by
    have h1 : Nat.ceil (4 * T) ≤ 2 ^ K_lin := Nat.le_pow_clog (by norm_num) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let K_sh : Amb d → Amb d → ℝ := fun a b =>
    stressChi (‖a - b‖ / T) * stressChi ‖a - b‖ * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b
  have hK_sh_meas : Measurable (Function.uncurry K_sh) := by
    have hsub : Continuous (fun p : Amb d × Amb d => p.1 - p.2) := continuous_fst.sub continuous_snd
    have hc1 : Measurable (fun p : Amb d × Amb d => stressChi (‖p.1 - p.2‖ / T) * stressChi ‖p.1 - p.2‖ * (-s)) :=
      (((stressChi_contDiff.continuous.comp (hsub.norm.div_const T)).mul
        (stressChi_contDiff.continuous.comp hsub.norm)).mul continuous_const).measurable
    have hc2 : Measurable (fun p : Amb d × Amb d => ‖p.1 - p.2‖ ^ (-s - 2)) :=
      (hsub.norm.measurable).pow_const (-s - 2)
    exact (hc1.mul hc2).mul htle_cont.measurable
  have hK_sh_tr_meas : Measurable (Function.uncurry K_sh_tr) :=
    Measurable.ite ((measurableSet_le continuous_fst.norm.measurable measurable_const).inter
      (measurableSet_le continuous_snd.norm.measurable measurable_const)) hK_sh_meas measurable_const
  have hK_shell_cont : ∀ k : ℕ, Continuous (Function.uncurry (K_shell k)) := fun k => by
    have hsub : Continuous (fun p : Amb d × Amb d => p.1 - p.2) := continuous_fst.sub continuous_snd
    exact ((continuous_const.mul (stressChi_contDiff.continuous.comp (hsub.norm.div_const T))).mul
      ((rieszShellK_contDiff (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))).continuous.comp hsub)).mul htle_cont
  have hsplit_ker : ∀ a b : Amb d,
      stressChi (‖a - b‖ / T) * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b =
        K_sh a b + ∑ k ∈ Finset.range K_lin, K_shell k a b := fun a b => by
    by_cases h2T : 2 * T < ‖a - b‖
    · have h0 : stressChi (‖a - b‖ / T) = 0 := stressChi_zero_of_two_le (by rw [le_div_iff₀ hT_pos]; linarith)
      simp [K_sh, K_shell, h0]
    · push Not at h2T
      have htel := shellBump_telescoping ‖a - b‖ K_lin
      have h1K : stressChi (‖a - b‖ / (2 : ℝ) ^ K_lin) = 1 :=
        stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      rw [h1K] at htel
      have hsum_eq : (∑ k ∈ Finset.range K_lin, K_shell k a b) =
          stressChi (‖a - b‖ / T) * (∑ k ∈ Finset.range K_lin, shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1))) *
            (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by dsimp only [K_shell, rieszShellK]; ring
      rw [hsum_eq]; dsimp only [K_sh]
      have hfac : stressChi (‖a - b‖ / T) * stressChi ‖a - b‖ * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b +
            stressChi (‖a - b‖ / T) * (∑ k ∈ Finset.range K_lin, shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1))) *
              (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b =
          stressChi (‖a - b‖ / T) * (stressChi ‖a - b‖ + ∑ k ∈ Finset.range K_lin, shellBump (‖a - b‖ / (2 : ℝ) ^ (k + 1))) *
            (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b := by ring
      rw [hfac, ← htel]; ring
  have hsum_cd : Continuous (Function.uncurry fun a b => ∑ k ∈ Finset.range K_lin, K_shell k a b) := by
    have heq : (Function.uncurry fun a b => ∑ k ∈ Finset.range K_lin, K_shell k a b) =
        fun p => ∑ k ∈ Finset.range K_lin, Function.uncurry (K_shell k) p := by ext p; rfl
    rw [heq]; exact continuous_finsetSum _ fun k _ => hK_shell_cont k
  have hi_sh := integrable_riesz_prod_sigma (N := N) (K := K_sh_tr) (M := 686 * s * B * T⁻¹) hd hN hsd
    hE₁ hE₂ hK_sh_tr_meas (by positivity) (fun a b => by
      dsimp only [K_sh_tr]; split_ifs with h
      · exact (tanLinErr_K_sh_dom hs_pos hR_ge1 hT1 hT3R hB hv1_bd hv2_bd h.1).trans
          (mul_le_mul_of_nonneg_left (shortRieszK_le s (a - b)) (by positivity))
      · rw [abs_zero]; positivity)
  have hi_sum := integrable_cont_prod_sigma (N := N) (K := fun a b => ∑ k ∈ Finset.range K_lin, K_shell k a b)
    hE₁ hE₂ hsum_cd
  dsimp only at hi_sh hi_sum
  have hK_sh_tr_eq : ∀ y₁ y₂ : S d, K_sh_tr (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) = K_sh (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) :=
    fun y₁ y₂ => by
      have h1 : ‖R • (y₁ : Amb d)‖ ≤ 2 * R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₁.2, mul_one]; linarith
      have h2 : ‖R • (y₂ : Amb d)‖ ≤ 2 * R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₂.2, mul_one]; linarith
      simp only [K_sh_tr, K_sh, h1, h2, and_self, ite_true]
  rw [ptsDoubleOn_congr (K₂ := fun a b => K_sh_tr a b + ∑ k ∈ Finset.range K_lin, K_shell k a b)
      (fun y₁ y₂ _ _ _ => by rw [hK_sh_tr_eq]; exact hsplit_ker _ _) hd,
    ptsDoubleOn_add (K₁ := K_sh_tr) (K₂ := fun a b => ∑ k ∈ Finset.range K_lin, K_shell k a b)
      (fun i => hi_sh.1 (x i)) (fun i => hi_sum.1 (x i))
      (fun j => hi_sh.2.1 (x j)) (fun j => hi_sum.2.1 (x j)) hi_sh.2.2 hi_sum.2.2,
    ptsDoubleOn_finset_sum_cont hE₁ hE₂ (Finset.range K_lin) K_shell (fun k _ => hK_shell_cont k)]

/-- Pure real sum splitter over small and big shells for `tanLinErr_double_bound`. -/
private lemma tanLinErr_shell_split_sum_bound {T R α_hi M_sm M_bg : ℝ}
    (hT1 : 1 ≤ T) (hα_pos : 0 < α_hi) (hMs : 0 ≤ M_sm) (hMb : 0 ≤ M_bg)
    (f : ℕ → ℝ)
    (hzero_big : ∀ k : ℕ, 4 * T ≤ (2 : ℝ) ^ (k + 1) → f k = 0)
    (hsmall : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) < 4 * T → 8 * (2 : ℝ) ^ (k + 1) ≤ 3 * R →
      |f k| ≤ M_sm * ((2 : ℝ) ^ α_hi) ^ k)
    (hbig : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) < 4 * T → 3 * R < 8 * (2 : ℝ) ^ (k + 1) →
      |f k| ≤ M_bg)
    (hT3R : T ≤ 3 * R) :
    let K_lin : ℕ := Nat.clog 2 (Nat.ceil (4 * T))
    |∑ k ∈ Finset.range K_lin, f k| ≤
      M_sm * (((2 : ℝ) ^ α_hi - 1)⁻¹ * (10 : ℝ) ^ α_hi * T ^ α_hi) + 5 * M_bg := by
  intro K_lin
  have hT_pos : 0 < T := by linarith
  have h2α_gt1 : 1 < (2 : ℝ) ^ α_hi := Real.one_lt_rpow (by norm_num) hα_pos
  have h2K_lt : (2 : ℝ) ^ K_lin ≤ 10 * T := by
    by_cases hK0 : K_lin = 0
    · rw [hK0, pow_zero]; linarith
    · have h1lt : 1 < Nat.ceil (4 * T) := Nat.lt_ceil.mpr (by push_cast; linarith)
      have hlt : 2 ^ (K_lin - 1) < Nat.ceil (4 * T) := Nat.pow_pred_clog_lt_self 2 h1lt
      have hceil_le : (Nat.ceil (4 * T) : ℝ) < 4 * T + 1 := Nat.ceil_lt_add_one (by positivity)
      have hpow_eq : (2 : ℝ) ^ K_lin = 2 * (2 : ℝ) ^ (K_lin - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hK0)]
      have hlt_r : ((2 ^ (K_lin - 1) : ℕ) : ℝ) < (Nat.ceil (4 * T) : ℝ) := by exact_mod_cast hlt
      push_cast at hlt_r
      linarith
  let F_small : Finset ℕ := (Finset.range K_lin).filter (fun k => (2 : ℝ) ^ (k + 1) < 4 * T ∧ 8 * (2 : ℝ) ^ (k + 1) ≤ 3 * R)
  let F_big : Finset ℕ := (Finset.range K_lin).filter (fun k => (2 : ℝ) ^ (k + 1) < 4 * T ∧ 3 * R < 8 * (2 : ℝ) ^ (k + 1))
  have hdisj : Disjoint F_small F_big := Finset.disjoint_filter.mpr fun k _ h1 h2 => by linarith only [h1.2, h2.2]
  have hsum_eq : ∑ k ∈ Finset.range K_lin, |f k| = ∑ k ∈ F_small ∪ F_big, |f k| := by
    refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
    intro k hk hnot
    by_contra hne
    have hhi : (2 : ℝ) ^ (k + 1) < 4 * T := by
      by_contra hge; push Not at hge; exact hne (by rw [hzero_big k hge, abs_zero])
    apply hnot; rw [Finset.mem_union]
    rcases le_or_gt (8 * (2 : ℝ) ^ (k + 1)) (3 * R) with hle | hgt
    · exact Or.inl (Finset.mem_filter.mpr ⟨hk, hhi, hle⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hk, hhi, hgt⟩)
  have hgeo : ∑ k ∈ F_small, ((2 : ℝ) ^ α_hi) ^ k ≤ ((2 : ℝ) ^ α_hi - 1)⁻¹ * (10 : ℝ) ^ α_hi * T ^ α_hi := by
    calc ∑ k ∈ F_small, ((2 : ℝ) ^ α_hi) ^ k
        ≤ ∑ k ∈ Finset.range K_lin, ((2 : ℝ) ^ α_hi) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (((2 : ℝ) ^ α_hi) ^ K_lin - 1) / ((2 : ℝ) ^ α_hi - 1) := geom_sum_eq h2α_gt1.ne' K_lin
      _ ≤ (((2 : ℝ) ^ K_lin) ^ α_hi) / ((2 : ℝ) ^ α_hi - 1) := by
          have heq : ((2 : ℝ) ^ α_hi) ^ K_lin = ((2 : ℝ) ^ K_lin) ^ α_hi := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ α_hi) K_lin, ← Real.rpow_mul (by norm_num),
              mul_comm α_hi (K_lin : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
          rw [heq]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ (10 * T) ^ α_hi / ((2 : ℝ) ^ α_hi - 1) :=
          div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) h2K_lt hα_pos.le) (by linarith)
      _ = ((2 : ℝ) ^ α_hi - 1)⁻¹ * (10 : ℝ) ^ α_hi * T ^ α_hi := by
          rw [Real.mul_rpow (by norm_num) hT_pos.le, div_eq_mul_inv]; ring
  have hsmall_tot : ∑ k ∈ F_small, |f k| ≤ M_sm * (((2 : ℝ) ^ α_hi - 1)⁻¹ * (10 : ℝ) ^ α_hi * T ^ α_hi) := by
    calc ∑ k ∈ F_small, |f k|
        ≤ ∑ k ∈ F_small, (M_sm * ((2 : ℝ) ^ α_hi) ^ k) :=
          Finset.sum_le_sum fun k hk => by
            have hm := (Finset.mem_filter.mp hk).2; exact hsmall k hm.1 hm.2
      _ = M_sm * ∑ k ∈ F_small, ((2 : ℝ) ^ α_hi) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ M_sm * (((2 : ℝ) ^ α_hi - 1)⁻¹ * (10 : ℝ) ^ α_hi * T ^ α_hi) := mul_le_mul_of_nonneg_left hgeo hMs
  have hcard_big : F_big.card ≤ 5 := by
    by_cases hne : F_big.Nonempty
    · let k0 : ℕ := F_big.min' hne
      have hk0_gt : 3 * R < 8 * (2 : ℝ) ^ (k0 + 1) := (Finset.mem_filter.mp (Finset.min'_mem F_big hne)).2.2
      have hsub_ico : F_big ⊆ Finset.Ico k0 (k0 + 5) := fun k hk => by
        have hge : k0 ≤ k := Finset.min'_le F_big k hk
        have hlt_12 : (2 : ℝ) ^ (k + 1) < 12 * R := by linarith only [(Finset.mem_filter.mp hk).2.1, hT3R]
        have hlt_pow : (2 : ℝ) ^ (k + 1) < (2 : ℝ) ^ (k0 + 1 + 5) := by
          conv_rhs => rw [pow_add, show (2 : ℝ) ^ 5 = 32 by norm_num]
          linarith only [hlt_12, hk0_gt]
        have hk_lt : k < k0 + 5 := by
          by_contra hge5; push Not at hge5
          have hle_p : (2 : ℝ) ^ (k0 + 1 + 5) ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith only [hlt_pow, hle_p]
        exact Finset.mem_Ico.mpr ⟨hge, hk_lt⟩
      exact (Finset.card_le_card hsub_ico).trans (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hbig_tot : ∑ k ∈ F_big, |f k| ≤ 5 * M_bg := by
    calc ∑ k ∈ F_big, |f k|
        ≤ ∑ _k ∈ F_big, M_bg := Finset.sum_le_sum fun k hk => by
          have hm := (Finset.mem_filter.mp hk).2; exact hbig k hm.1 hm.2
      _ = (F_big.card : ℝ) * M_bg := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * M_bg := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_big) hMb
  calc |∑ k ∈ Finset.range K_lin, f k|
      ≤ ∑ k ∈ Finset.range K_lin, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ F_small, |f k| + ∑ k ∈ F_big, |f k| := by rw [hsum_eq, Finset.sum_union hdisj]
    _ ≤ M_sm * (((2 : ℝ) ^ α_hi - 1)⁻¹ * (10 : ℝ) ^ α_hi * T ^ α_hi) + 5 * M_bg := (add_le_add hsmall_tot hbig_tot)

/-- Short-range term bound factored out of `tanLinErr_double_bound`. -/
private lemma tanLinErr_double_short_bound {d N m_ord : ℕ} (hd : 2 ≤ d)
    {s p γ c_sep C_cov C_sc C_sh_dom C_vol C_cnt : ℝ}
    (hs_pos : 0 < s) (hγ_lt1 : γ < 1)
    (hC_sh_dom : 0 < C_sh_dom) (hC_vol : 1 ≤ C_vol) (hC_cnt : 1 ≤ C_cnt)
    {x : Fin N → S d} (hcfg : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
    {E₁ E₂ : Set (Amb d)} (hE₁_m : MeasurableSet E₁) (hE₂_m : MeasurableSet E₂)
    {x₀ : Amb d} (_hx₀ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    {T B : ℝ} (hT1 : 1 ≤ T) (hT3R : T ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (hB : 0 ≤ B)
    {v : Amb d → Amb d}
    (hv_supp : ∀ y : Amb d, 3 * T < ‖y - x₀‖ → v y = 0)
    (hv1_bd : ∀ y : Amb d, ‖iteratedFDeriv ℝ 1 v y‖ ≤ B)
    (hv2_bd : ∀ y : Amb d, ‖iteratedFDeriv ℝ 2 v y‖ ≤ B * T⁻¹)
    (hsh_dom : ∀ {E₁' E₂' : Set (Amb d)}, MeasurableSet E₁' → MeasurableSet E₂' →
      ∀ {M₁ M₂ V₁ M_sh : ℝ}, 0 ≤ M₁ → 0 ≤ M₂ → 0 ≤ V₁ → 0 ≤ M_sh →
        ∀ {K_sh : Amb d → Amb d → ℝ},
          let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
          (∀ y₁ y₂ : S d, R • (y₁ : Amb d) ∈ E₁' → R • (y₂ : Amb d) ∈ E₂' → y₁ ≠ y₂ →
            |K_sh (R • (y₁ : Amb d)) (R • (y₂ : Amb d))| ≤ M_sh * shortRieszK s (R • (y₁ : Amb d) - R • (y₂ : Amb d))) →
          (∀ i j : Fin N, i ≠ j → R • (x i : Amb d) ∈ E₁' → R • (x j : Amb d) ∈ E₁' →
            c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖) →
          (∀ i j : Fin N, i ≠ j → R • (x i : Amb d) ∈ E₂' → R • (x j : Amb d) ∈ E₂' →
            c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖) →
          (∀ i j : Fin N, x i ≠ x j → R • (x i : Amb d) ∈ E₁' → R • (x j : Amb d) ∈ E₂' →
            c_sep ≤ ‖R • (x i : Amb d) - R • (x j : Amb d)‖) →
          ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ E₁')).card : ℝ) ≤ M₁ →
          ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ E₂')).card : ℝ) ≤ M₂ →
          (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E₁'} ≤ V₁ →
          |ptsDoubleOn d N N N x x E₁' E₂' K_sh| ≤ C_sh_dom * M_sh * (M₁ + M₂ + V₁))
    (hvol_11 : (N : ℝ) * (sigma d).real {y : S d | ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (y : Amb d) ∈ Metric.closedBall x₀ (11 * T)} ≤
      C_vol * (11 * T) ^ d)
    (hcard_11 : ∀ {r_b : ℝ}, 1 ≤ r_b → r_b ≤ 3 * (11 * T) →
      ((Finset.univ.filter (fun i : Fin N => ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (x i : Amb d) ∈ Metric.closedBall x₀ r_b)).card : ℝ) ≤
        C_cnt * (11 * T) ^ d) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let K_sh_tr : Amb d → Amb d → ℝ := fun a b =>
      if ‖a‖ ≤ 2 * R ∧ ‖b‖ ≤ 2 * R then
        stressChi (‖a - b‖ / T) * stressChi ‖a - b‖ * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b
      else 0
    |ptsDoubleOn d N N N x x E₁ E₂ K_sh_tr| ≤
      (C_sh_dom * (686 * s) * (C_cnt + C_cnt + C_vol) * (11 : ℝ) ^ d) * B * T ^ ((d : ℝ) - γ) := by
  intro R K_sh_tr
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hR_ge1 : 1 ≤ R := scaleR_ge_one hcfg.hN
  have hT_pos : 0 < T := by linarith only [hT1]
  have hK_sh_tr_eq : ∀ y₁ y₂ : S d, K_sh_tr (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) =
      stressChi (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ / T) * stressChi ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ *
        (-s) * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) *
        Part4bGeomOps.tanLinErrKernel R v (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) := fun y₁ y₂ => by
    have h1 : ‖R • (y₁ : Amb d)‖ ≤ 2 * R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₁.2, mul_one]; linarith only [hR_pos]
    have h2 : ‖R • (y₂ : Amb d)‖ ≤ 2 * R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₂.2, mul_one]; linarith only [hR_pos]
    simp only [K_sh_tr, h1, h2, and_self, ite_true]
  let E_b1 : Set (Amb d) := E₁ ∩ Metric.closedBall x₀ (11 * T)
  let E_b2 : Set (Amb d) := E₂ ∩ Metric.closedBall x₀ (11 * T + 2)
  have hEb1_m : MeasurableSet E_b1 := hE₁_m.inter measurableSet_closedBall
  have hEb2_m : MeasurableSet E_b2 := hE₂_m.inter measurableSet_closedBall
  have hcongr_b : ptsDoubleOn d N N N x x E₁ E₂ K_sh_tr = ptsDoubleOn d N N N x x E_b1 E_b2 K_sh_tr := by
    refine ptsDoubleOn_congr_sets (E₁ := E₁) (E₂ := E₂) (E₁' := E_b1) (E₂' := E_b2)
      hd Set.inter_subset_left Set.inter_subset_left fun y₁ y₂ hy₁ hy₂ _ hK => ⟨⟨hy₁, ?_⟩, ⟨hy₂, ?_⟩⟩
    · by_contra hnm; apply hK; rw [hK_sh_tr_eq]
      have hgt : 11 * T < ‖R • (y₁ : Amb d) - x₀‖ := by
        have h' : ¬ dist (R • (y₁ : Amb d)) x₀ ≤ 11 * T := fun hc => hnm (Metric.mem_closedBall.mpr hc)
        rw [dist_eq_norm] at h'; linarith only [h']
      by_cases hd2 : 2 ≤ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖
      · rw [stressChi_zero_of_two_le hd2, mul_zero, zero_mul, zero_mul, zero_mul]
      · push Not at hd2
        rw [tanLinErrKernel_eq_zero_of_far (r := 1) hv_supp (by linarith only [hd2]) (by linarith only [hgt, hT1]), mul_zero]
    · by_contra hnm; apply hK; rw [hK_sh_tr_eq]
      have hgt2 : 11 * T + 2 < ‖R • (y₂ : Amb d) - x₀‖ := by
        have h' : ¬ dist (R • (y₂ : Amb d)) x₀ ≤ 11 * T + 2 := fun hc => hnm (Metric.mem_closedBall.mpr hc)
        rw [dist_eq_norm] at h'; linarith only [h']
      by_cases hd2 : 2 ≤ ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖
      · rw [stressChi_zero_of_two_le hd2, mul_zero, zero_mul, zero_mul, zero_mul]
      · push Not at hd2
        have hgt1 : 3 * T + 2 * 1 < ‖R • (y₁ : Amb d) - x₀‖ := by
          have htri := norm_add_le (R • (y₂ : Amb d) - R • (y₁ : Amb d)) (R • (y₁ : Amb d) - x₀)
          rw [sub_add_sub_cancel, norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d))] at htri
          linarith only [htri, hgt2, hd2, hT1]
        rw [tanLinErrKernel_eq_zero_of_far (r := 1) hv_supp (by linarith only [hd2]) hgt1, mul_zero]
  rw [hcongr_b]
  have hvol_sub : (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ E_b1} ≤ C_vol * (11 * T) ^ d :=
    (mul_le_mul_of_nonneg_left (measureReal_mono (show {y : S d | R • (y : Amb d) ∈ E_b1} ⊆
      {y : S d | R • (y : Amb d) ∈ Metric.closedBall x₀ (11 * T)} from fun _ hy => hy.2) (measure_ne_top _ _))
      (Nat.cast_nonneg N)).trans hvol_11
  have hsub1 : Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ E_b1) ⊆
      Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ Metric.closedBall x₀ (11 * T)) :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
  have hsub2 : Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ E_b2) ⊆
      Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ Metric.closedBall x₀ (11 * T + 2)) :=
    fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.2⟩
  have hcard1_sub : ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ E_b1)).card : ℝ) ≤ C_cnt * (11 * T) ^ d :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub1)).trans (hcard_11 (r_b := 11 * T) (by linarith only [hT1]) (by linarith only [hT1]))
  have hcard2_sub : ((Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ E_b2)).card : ℝ) ≤ C_cnt * (11 * T) ^ d :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub2)).trans (hcard_11 (r_b := 11 * T + 2) (by linarith only [hT1]) (by linarith only [hT1]))
  dsimp only [R] at hcard1_sub hcard2_sub hvol_sub
  have h11T_nn : 0 ≤ (11 * T) ^ d := pow_nonneg (by linarith only [hT1]) d
  have hMsh_nn : 0 ≤ 686 * s * B * T⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs_pos.le) hB) (inv_nonneg.mpr hT_pos.le)
  have hbd := hsh_dom hEb1_m hEb2_m (M₁ := C_cnt * (11 * T) ^ d) (M₂ := C_cnt * (11 * T) ^ d)
    (V₁ := C_vol * (11 * T) ^ d) (M_sh := 686 * s * B * T⁻¹) (K_sh := K_sh_tr)
    (mul_nonneg (by linarith only [hC_cnt]) h11T_nn) (mul_nonneg (by linarith only [hC_cnt]) h11T_nn)
    (mul_nonneg (by linarith only [hC_vol]) h11T_nn) hMsh_nn
    (fun y₁ y₂ _ _ _ => by
      rw [hK_sh_tr_eq]
      have h1 : ‖R • (y₁ : Amb d)‖ ≤ 2 * R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, mem_sphere_zero_iff_norm.mp y₁.2, mul_one]; linarith only [hR_pos]
      exact tanLinErr_K_sh_dom hs_pos hR_ge1 hT1 hT3R hB hv1_bd hv2_bd h1)
    (fun i j hij _ _ => sep_rescaled hcfg hij) (fun i j hij _ _ => sep_rescaled hcfg hij)
    (fun i j hne _ _ => sep_rescaled hcfg (fun h => hne (congrArg x h)))
    (by convert hcard1_sub) (by convert hcard2_sub) hvol_sub
  have hTpow : T⁻¹ * T ^ d ≤ T ^ ((d : ℝ) - γ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_natCast T d, ← Real.rpow_add hT_pos]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hγ_lt1])
  have hCnn : 0 ≤ C_sh_dom * (686 * s) * (C_cnt + C_cnt + C_vol) * (11 : ℝ) ^ d :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_sh_dom.le (by linarith only [hs_pos])) (by linarith only [hC_cnt, hC_vol]))
      (pow_nonneg (by norm_num) _)
  calc |ptsDoubleOn d N N N x x E_b1 E_b2 K_sh_tr|
      ≤ C_sh_dom * (686 * s * B * T⁻¹) * (C_cnt * (11 * T) ^ d + C_cnt * (11 * T) ^ d + C_vol * (11 * T) ^ d) := hbd
    _ = (C_sh_dom * (686 * s) * (C_cnt + C_cnt + C_vol) * (11 : ℝ) ^ d) * B * (T⁻¹ * T ^ d) := by rw [mul_pow]; ring
    _ ≤ (C_sh_dom * (686 * s) * (C_cnt + C_cnt + C_vol) * (11 : ℝ) ^ d) * B * T ^ ((d : ℝ) - γ) :=
        mul_le_mul_of_nonneg_left hTpow (mul_nonneg hCnn hB)

/-- Unified near-zone tangential linearization error bound for BOTH (S9) and §S10 `first_var_bound`.
For any `E₁, E₂` with `HasClippedCount` and any `v ∈ ContDiff ℝ (2 * m_ord + 2)` supported in
`closedBall x₀ (3 * T)` with `‖D^l v y‖ ≤ B * T ^ (1 - l)`:
`|ptsDoubleOn E₁ E₂ (stressChi (‖a-b‖/T) * (-s) * ‖a-b‖^(-s-2) * tanLinErrKernel R v a b)| ≤ C * (1 + C₁ * C₂) * B * T ^ (d - γ)`. -/
theorem tanLinErr_double_bound {d : ℕ} (hd : 2 ≤ d) {s p γ : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1) (hγ_lta : γ < 2 * p - ((d : ℝ) - s))
    (m_ord : ℕ) {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) :
    ∃ C_lin : ℝ, 0 < C_lin ∧
      ∀ {N : ℕ} {x : Fin N → S d} (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {C₁ C₂ : ℝ} {E₁ E₂ : Set (Amb d)}
        (_ : HasClippedCount d N N x p m_ord C₁ E₁)
        (_ : HasClippedCount d N N x p m_ord C₂ E₂)
        {x₀ : Amb d} (_ : ‖x₀‖ = (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {T B : ℝ} (_ : 1 ≤ T) (_ : T ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) (_ : 0 ≤ B)
        {v : Amb d → Amb d}
        (_ : ContDiff ℝ ((2 * m_ord + 2 : ℕ) : ℕ∞) v)
        (_ : ∀ y : Amb d, 3 * T < ‖y - x₀‖ → v y = 0)
        (_ : ∀ l ≤ 2 * m_ord + 2, ∀ y : Amb d, ‖iteratedFDeriv ℝ l v y‖ ≤ B * T ^ (1 - (l : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        |ptsDoubleOn d N N N x x E₁ E₂ (fun a b =>
          stressChi (‖a - b‖ / T) * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b)| ≤
          C_lin * (1 + C₁ * C₂) * B * T ^ ((d : ℝ) - γ) := by
  have _ := hγ_pos
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hs_gt, this]
  have hp_pos : 0 < p := by linarith only [hsd, hp_lo]
  let a_exp : ℝ := 2 * p - ((d : ℝ) - s)
  have ha_pos : 0 < a_exp := by dsimp only [a_exp]; linarith only [hsd, hp_lo, hp_pos]
  obtain ⟨C_sh_dom, hC_sh_dom, hsh_dom⟩ := ptsDoubleOn_short_dominated_bound hd hs_pos hsd hc_sep
  obtain ⟨C_vol, C_cnt, hC_vol, hC_cnt, hball_vc⟩ := ball_vol_and_pts_card_bounds hd hc_sep
  obtain ⟨C_msh, hC_msh, hmsh⟩ := ptsDoubleOn_mixed_shell_supp_bound hd m_ord
  obtain ⟨C_mbig, hC_mbig, hmbig⟩ := ptsDoubleOn_mixed_big_shell_pou_bound hd m_ord
  obtain ⟨C_lsh, hC_lsh, hlsh⟩ := tanLinErr_shell_mixed_bounds (d := d) s hs_pos m_ord
  obtain ⟨C_tle0, _, htle0⟩ := Part4bGeomOps.tanLinErrKernel_mixed_deriv_bounds (d := d) m_ord
  let α_hi : ℝ := max ((1 - γ) / 2) ((1 - a_exp + (1 - γ)) / 2)
  have hα_pos : 0 < α_hi := lt_of_lt_of_le (by linarith only [hγ_lt1]) (le_max_left _ _)
  have hα_ge : 1 - a_exp ≤ α_hi := le_trans (by dsimp only [a_exp]; linarith only [hγ_lta]) (le_max_right _ _)
  have hα_le : α_hi ≤ 1 - γ := max_le (by linarith only [hγ_lt1]) (by dsimp only [a_exp]; linarith only [hγ_lta])
  have h2α_gt1 : 1 < (2 : ℝ) ^ α_hi := Real.one_lt_rpow (by norm_num) hα_pos
  let C_sh_lin : ℝ := C_sh_dom * (686 * s) * (C_cnt + C_cnt + C_vol) * (11 : ℝ) ^ d
  have hCsh_nn : 0 ≤ C_sh_lin :=
    mul_nonneg (mul_nonneg (mul_nonneg hC_sh_dom.le (by positivity)) (by linarith only [hC_cnt, hC_vol])) (pow_nonneg (by norm_num) _)
  let C_sm_lin : ℝ := C_msh * C_lsh * (11 : ℝ) ^ d * ((2 : ℝ) ^ α_hi - 1)⁻¹ * (20 : ℝ) ^ α_hi
  have hCsm_nn : 0 ≤ C_sm_lin :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hC_msh]) (by linarith only [hC_lsh]))
      (pow_nonneg (by norm_num) _)) (inv_nonneg.mpr (by linarith only [h2α_gt1]))) (Real.rpow_nonneg (by norm_num) _)
  let C_bg_lin : ℝ := 5 * C_mbig * C_lsh * (4 * (8 / 3 : ℝ) ^ s) * (32 / 3 : ℝ) ^ d * (3 : ℝ) ^ a_exp
  have hCbg_nn : 0 ≤ C_bg_lin :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hC_mbig]))
      (by linarith only [hC_lsh])) (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)))
      (pow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by norm_num) _)
  let C_lin : ℝ := C_sh_lin + C_sm_lin + C_bg_lin + 1
  have hClin_pos : 0 < C_lin := by dsimp only [C_lin]; linarith only [hCsh_nn, hCsm_nn, hCbg_nn]
  refine ⟨C_lin, hClin_pos, fun {N x} hcfg {C₁ C₂ E₁ E₂} hE₁ hE₂ {x₀} hx₀ {T B} hT1 hT3R hB {v} hv_cd hv_supp hv_bd => ?_⟩
  intro R
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hR_ge1 : 1 ≤ R := scaleR_ge_one hcfg.hN
  have hT_pos : 0 < T := by linarith only [hT1]
  have hC1_nn : 0 ≤ C₁ := hE₁.2.1
  have hC2_nn : 0 ≤ C₂ := hE₂.2.1
  have h1CC : 1 ≤ 1 + C₁ * C₂ := by linarith only [mul_nonneg hC1_nn hC2_nn]
  have hCC_le : C₁ * C₂ ≤ 1 + C₁ * C₂ := by linarith only []
  have hv1_bd : ∀ y : Amb d, ‖iteratedFDeriv ℝ 1 v y‖ ≤ B := fun y => by
    have := hv_bd 1 (by omega) y; simpa using this
  have hv2_bd : ∀ y : Amb d, ‖iteratedFDeriv ℝ 2 v y‖ ≤ B * T⁻¹ := fun y => by
    have := hv_bd 2 (by omega) y
    rwa [show (1 : ℝ) - ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one] at this
  have htle_cont : Continuous (Function.uncurry (Part4bGeomOps.tanLinErrKernel R v)) :=
    (htle0 hR_pos hT1 hT3R one_pos (by linarith only [hT1]) hB (a := 0) (b := 0)
      (by rw [norm_zero]; linarith only [hR_pos]) (by rw [sub_self, norm_zero]; norm_num) hv_cd hv_bd).1.continuous
  let K_lin : ℕ := Nat.clog 2 (Nat.ceil (4 * T))
  let K_sh_tr : Amb d → Amb d → ℝ := fun a b =>
    if ‖a‖ ≤ 2 * R ∧ ‖b‖ ≤ 2 * R then
      stressChi (‖a - b‖ / T) * stressChi ‖a - b‖ * (-s) * ‖a - b‖ ^ (-s - 2) * Part4bGeomOps.tanLinErrKernel R v a b
    else 0
  let K_shell : ℕ → Amb d → Amb d → ℝ := fun k a b =>
    (-s) * stressChi (‖a - b‖ / T) * rieszShellK (s + 2) ((2 : ℝ) ^ (k + 1)) (a - b) * Part4bGeomOps.tanLinErrKernel R v a b
  rw [tanLinErr_double_decomp hd hcfg.hN hs_pos hsd hT1 hT3R hB hE₁.1 hE₂.1 htle_cont hv1_bd hv2_bd]
  -- Bound 1: Short-range term `K_sh_tr`
  obtain ⟨hvol_11, hcard_11⟩ := hball_vc hcfg hx₀ (by linarith only [hT1] : 1 ≤ 11 * T)
  have hshort_bd : |ptsDoubleOn d N N N x x E₁ E₂ K_sh_tr| ≤ C_sh_lin * B * T ^ ((d : ℝ) - γ) :=
    tanLinErr_double_short_bound hd hs_pos hγ_lt1 hC_sh_dom hC_vol hC_cnt hcfg hE₁.1 hE₂.1 hx₀
      hT1 hT3R hB hv_supp hv1_bd hv2_bd (fun h1 h2 => hsh_dom hcfg.hN h1 h2) hvol_11 hcard_11
  -- Bound 2: Dyadic shells via `tanLinErr_shell_split_sum_bound`
  let M_sm : ℝ := (C_msh * C_lsh * (11 : ℝ) ^ d * (2 : ℝ) ^ α_hi) * (C₁ * C₂) * B * (T ^ d / T)
  let M_bg : ℝ := (C_mbig * C_lsh * (4 * (8 / 3 : ℝ) ^ s) * (32 / 3 : ℝ) ^ d * (3 : ℝ) ^ a_exp) *
    (C₁ * C₂) * B * T ^ ((d : ℝ) - γ)
  have hMs_nn : 0 ≤ M_sm :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hC_msh])
      (by linarith only [hC_lsh])) (pow_nonneg (by norm_num) _)) (Real.rpow_nonneg two_pos.le _))
      (mul_nonneg hC1_nn hC2_nn)) hB) (div_nonneg (pow_nonneg hT_pos.le _) hT_pos.le)
  have hMb_nn : 0 ≤ M_bg :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hC_mbig])
      (by linarith only [hC_lsh])) (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)))
      (pow_nonneg (by norm_num) _)) (Real.rpow_nonneg (by norm_num) _))
      (mul_nonneg hC1_nn hC2_nn)) hB) (Real.rpow_nonneg hT_pos.le _)
  have hshells_tot : |∑ k ∈ Finset.range K_lin, ptsDoubleOn d N N N x x E₁ E₂ (K_shell k)| ≤
      (C_sm_lin + C_bg_lin) * (C₁ * C₂) * B * T ^ ((d : ℝ) - γ) := by
    have hsplit := tanLinErr_shell_split_sum_bound hT1 hα_pos hMs_nn hMb_nn
      (fun k => ptsDoubleOn d N N N x x E₁ E₂ (K_shell k))
      (fun k hk => by
        rw [ptsDoubleOn_congr (K₁ := K_shell k) (K₂ := fun _ _ => 0) (fun y₁ y₂ _ _ _ => ?_) hd]
        · simp [ptsDoubleOn, Set.indicator_apply]
        · by_cases hd2 : ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ≤ (2 : ℝ) ^ (k + 1) / 2
          · dsimp only [K_shell]; rw [rieszShellK_supp (pow_pos two_pos _) (Or.inl hd2), mul_zero, zero_mul]
          · push Not at hd2
            dsimp only [K_shell]
            rw [stressChi_zero_of_two_le (by rw [le_div_iff₀ hT_pos]; linarith only [hd2, hk]), mul_zero, zero_mul, zero_mul])
      (fun k hk_hi h8rk => by
        let rk : ℝ := (2 : ℝ) ^ (k + 1)
        have hrk_pos : 0 < rk := pow_pos two_pos _
        have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
        have hrk_hi : rk < 4 * T := hk_hi
        obtain ⟨hcont, h0, hsupp, hb, ha, hbd⟩ := hlsh hR_pos hT1 hT3R hrk1 hrk_hi hB hv_cd hv_bd
        have hsupp_a : ∀ y : S d, ∀ b : Amb d, 11 * T < ‖R • (y : Amb d) - x₀‖ → K_shell k (R • (y : Amb d)) b = 0 :=
          fun y b hy => by
            by_cases h2r : 2 * rk < ‖R • (y : Amb d) - b‖
            · exact hsupp _ _ h2r
            · push Not at h2r
              dsimp only [K_shell]
              rw [tanLinErrKernel_eq_zero_of_far (r := rk) hv_supp h2r (by linarith only [hrk_hi, hy]), mul_zero]
        have hM_nn : 0 ≤ C_lsh * B * (rk ^ (1 - s) / T) :=
          mul_nonneg (mul_nonneg (by linarith only [hC_lsh]) hB) (div_nonneg (Real.rpow_nonneg hrk_pos.le _) hT_pos.le)
        have h1 := hmsh hcfg.hN hp_pos.le hE₁ hE₂ hx₀ (by linarith only [hT1] : 0 ≤ 11 * T) hrk1 h8rk hM_nn
          hcont h0 hsupp hsupp_a hb ha hbd
        have hmax_eq : max 1 (11 * T / rk) = 11 * T / rk := max_eq_right ((one_le_div hrk_pos).mpr (by linarith only [hrk_hi, hT_pos]))
        rw [hmax_eq] at h1
        have hexp : rk ^ (1 - s) * ((11 * T / rk) ^ d * rk ^ (2 * ((d : ℝ) - p))) =
            (11 : ℝ) ^ d * T ^ d * rk ^ (1 - a_exp) := by
          rw [div_pow, mul_pow, div_eq_mul_inv, ← Real.rpow_natCast rk d, ← Real.rpow_neg hrk_pos.le]
          have hcomb : rk ^ (1 - s) * (rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p))) = rk ^ (1 - a_exp) := by
            rw [← Real.rpow_add hrk_pos, ← Real.rpow_add hrk_pos]; congr 1; dsimp only [a_exp]; ring
          calc rk ^ (1 - s) * ((11 : ℝ) ^ d * T ^ d * rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)))
              = (11 : ℝ) ^ d * T ^ d * (rk ^ (1 - s) * (rk ^ (-(d : ℝ)) * rk ^ (2 * ((d : ℝ) - p)))) := by ring
            _ = (11 : ℝ) ^ d * T ^ d * rk ^ (1 - a_exp) := by rw [hcomb]
        have hrk_α : rk ^ (1 - a_exp) ≤ (2 : ℝ) ^ α_hi * ((2 : ℝ) ^ α_hi) ^ k := by
          calc rk ^ (1 - a_exp) ≤ rk ^ α_hi := Real.rpow_le_rpow_of_exponent_le hrk1 hα_ge
            _ = ((2 : ℝ) ^ α_hi) ^ (k + 1) := by
                dsimp only [rk]
                rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num),
                  mul_comm ((k + 1 : ℕ) : ℝ) α_hi, Real.rpow_mul (by norm_num), Real.rpow_natCast]
            _ = (2 : ℝ) ^ α_hi * ((2 : ℝ) ^ α_hi) ^ k := by rw [pow_succ']
        have hcoef_nn : 0 ≤ (C_msh * C_lsh * (11 : ℝ) ^ d) * (C₁ * C₂) * B * (T ^ d / T) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hC_msh]) (by linarith only [hC_lsh]))
            (pow_nonneg (by norm_num) _)) (mul_nonneg hC1_nn hC2_nn)) hB) (div_nonneg (pow_nonneg hT_pos.le _) hT_pos.le)
        refine h1.trans ?_
        calc C_msh * C₁ * C₂ * (C_lsh * B * (rk ^ (1 - s) / T)) * (11 * T / rk) ^ d * rk ^ (2 * ((d : ℝ) - p))
            = C_msh * C_lsh * (C₁ * C₂) * B * T⁻¹ * (rk ^ (1 - s) * ((11 * T / rk) ^ d * rk ^ (2 * ((d : ℝ) - p)))) := by ring
          _ = (C_msh * C_lsh * (11 : ℝ) ^ d) * (C₁ * C₂) * B * (T ^ d / T) * rk ^ (1 - a_exp) := by rw [hexp]; ring
          _ ≤ (C_msh * C_lsh * (11 : ℝ) ^ d) * (C₁ * C₂) * B * (T ^ d / T) * ((2 : ℝ) ^ α_hi * ((2 : ℝ) ^ α_hi) ^ k) :=
              mul_le_mul_of_nonneg_left hrk_α hcoef_nn
          _ = M_sm * ((2 : ℝ) ^ α_hi) ^ k := by dsimp only [M_sm]; ring)
      (fun k hk_hi h3R_lt => by
        let rk : ℝ := (2 : ℝ) ^ (k + 1)
        have hrk_pos : 0 < rk := pow_pos two_pos _
        have hrk1 : 1 ≤ rk := one_le_pow₀ (by norm_num)
        have hrk_hi : rk < 4 * T := hk_hi
        have h3R_lt' : 3 * R < 8 * rk := h3R_lt
        have hT3R' : T ≤ 3 * R := hT3R
        obtain ⟨hcont, h0, _, hb, ha, hbd⟩ := hlsh hR_pos hT1 hT3R hrk1 hrk_hi hB hv_cd hv_bd
        have hM_nn : 0 ≤ C_lsh * B * (rk ^ (1 - s) / T) :=
          mul_nonneg (mul_nonneg (by linarith only [hC_lsh]) hB) (div_nonneg (Real.rpow_nonneg hrk_pos.le _) hT_pos.le)
        have h1 := hmbig hcfg.hN hp_pos.le hE₁ hE₂ hx₀ h3R_lt' hM_nn hcont h0 hb ha hbd
        dsimp only at h1
        have hR_le_T : R ≤ (32 / 3) * T := by linarith only [hrk_hi, h3R_lt']
        have hrk_T_bd : rk ^ (1 - s) / T ≤ (4 * (8 / 3 : ℝ) ^ s) * R ^ (-s) := by
          have h1' : rk ^ (1 - s) / T = (rk / T) * rk ^ (-s) := by
            rw [sub_eq_add_neg, Real.rpow_add hrk_pos, Real.rpow_one]; ring
          have h2 : rk / T ≤ 4 := (div_le_iff₀ hT_pos).mpr hrk_hi.le
          have h3 : rk ^ (-s) ≤ (8 / 3 : ℝ) ^ s * R ^ (-s) := by
            have hle := Real.rpow_le_rpow_of_nonpos (z := -s) (by linarith only [hR_pos] : (0 : ℝ) < (3 / 8) * R)
              (by linarith only [h3R_lt'] : (3 / 8) * R ≤ rk) (by linarith only [hs_pos] : -s ≤ 0)
            rw [Real.mul_rpow (by norm_num) hR_pos.le,
              show ((3 / 8 : ℝ) ^ (-s)) = (8 / 3 : ℝ) ^ s by
                rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num] at hle
            exact hle
          rw [h1']; exact (mul_le_mul h2 h3 (Real.rpow_nonneg hrk_pos.le _) (by norm_num)).trans_eq (by ring)
        have hRexp2 : R ^ (-s) * R ^ (2 * ((d : ℝ) - p)) = R ^ ((d : ℝ) - a_exp) := by
          rw [← Real.rpow_add hR_pos]; congr 1; dsimp only [a_exp]; ring
        have hR_to_T : R ^ ((d : ℝ) - a_exp) ≤ (32 / 3 : ℝ) ^ d * (3 : ℝ) ^ a_exp * T ^ ((d : ℝ) - γ) := by
          have hRd : R ^ (d : ℝ) ≤ (32 / 3 : ℝ) ^ d * T ^ (d : ℝ) := by
            rw [Real.rpow_natCast, Real.rpow_natCast, ← mul_pow]; exact pow_le_pow_left₀ hR_pos.le hR_le_T d
          have hRa : R ^ (-a_exp) ≤ (3 : ℝ) ^ a_exp * T ^ (-γ) := by
            have hle1 := Real.rpow_le_rpow_of_nonpos (z := -a_exp) (by linarith only [hT_pos] : (0 : ℝ) < (1 / 3) * T)
              (by linarith only [hT3R'] : (1 / 3) * T ≤ R) (by linarith only [ha_pos] : -a_exp ≤ 0)
            rw [Real.mul_rpow (by norm_num) hT_pos.le,
              show ((1 / 3 : ℝ) ^ (-a_exp)) = (3 : ℝ) ^ a_exp by
                rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]] at hle1
            exact hle1.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hT1 (by dsimp only [a_exp]; linarith only [hγ_lta]))
              (Real.rpow_nonneg (by norm_num) _))
          rw [sub_eq_add_neg, Real.rpow_add hR_pos, sub_eq_add_neg, Real.rpow_add hT_pos]
          calc R ^ (d : ℝ) * R ^ (-a_exp) ≤ ((32 / 3 : ℝ) ^ d * T ^ (d : ℝ)) * ((3 : ℝ) ^ a_exp * T ^ (-γ)) :=
                mul_le_mul hRd hRa (Real.rpow_nonneg hR_pos.le _) (mul_nonneg (pow_nonneg (by norm_num) _) (Real.rpow_nonneg hT_pos.le _))
            _ = (32 / 3 : ℝ) ^ d * (3 : ℝ) ^ a_exp * (T ^ (d : ℝ) * T ^ (-γ)) := by ring
        have hcb_nn : 0 ≤ C_mbig * C_lsh * (4 * (8 / 3 : ℝ) ^ s) * (C₁ * C₂) * B :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hC_mbig]) (by linarith only [hC_lsh]))
            (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))) (mul_nonneg hC1_nn hC2_nn)) hB
        calc |ptsDoubleOn d N N N x x E₁ E₂ (K_shell k)|
            ≤ C_mbig * C₁ * C₂ * (C_lsh * B * (rk ^ (1 - s) / T)) * R ^ (2 * ((d : ℝ) - p)) := h1
          _ ≤ C_mbig * C₁ * C₂ * (C_lsh * B * ((4 * (8 / 3 : ℝ) ^ s) * R ^ (-s))) * R ^ (2 * ((d : ℝ) - p)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hrk_T_bd (mul_nonneg (by linarith only [hC_lsh]) hB))
                (mul_nonneg (mul_nonneg (by linarith only [hC_mbig]) hC1_nn) hC2_nn))
                (Real.rpow_nonneg hR_pos.le _)
          _ = C_mbig * C_lsh * (4 * (8 / 3 : ℝ) ^ s) * (C₁ * C₂) * B * (R ^ (-s) * R ^ (2 * ((d : ℝ) - p))) := by ring
          _ = C_mbig * C_lsh * (4 * (8 / 3 : ℝ) ^ s) * (C₁ * C₂) * B * R ^ ((d : ℝ) - a_exp) := by rw [hRexp2]
          _ ≤ C_mbig * C_lsh * (4 * (8 / 3 : ℝ) ^ s) * (C₁ * C₂) * B * ((32 / 3 : ℝ) ^ d * (3 : ℝ) ^ a_exp * T ^ ((d : ℝ) - γ)) :=
              mul_le_mul_of_nonneg_left hR_to_T hcb_nn
          _ = M_bg := by dsimp only [M_bg]; ring) hT3R
    have hTcomb : (T ^ d / T) * T ^ α_hi ≤ T ^ ((d : ℝ) - γ) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast T d, ← Real.rpow_neg_one, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith only [hα_le])
    have h20 : (2 : ℝ) ^ α_hi * (10 : ℝ) ^ α_hi = (20 : ℝ) ^ α_hi := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * 10 = 20 by norm_num]
    have hsm_le : M_sm * (((2 : ℝ) ^ α_hi - 1)⁻¹ * (10 : ℝ) ^ α_hi * T ^ α_hi) ≤
        C_sm_lin * (C₁ * C₂) * B * T ^ ((d : ℝ) - γ) := by
      calc M_sm * (((2 : ℝ) ^ α_hi - 1)⁻¹ * (10 : ℝ) ^ α_hi * T ^ α_hi)
          = C_msh * C_lsh * (11 : ℝ) ^ d * ((2 : ℝ) ^ α_hi - 1)⁻¹ * ((2 : ℝ) ^ α_hi * (10 : ℝ) ^ α_hi) *
              (C₁ * C₂) * B * ((T ^ d / T) * T ^ α_hi) := by dsimp only [M_sm]; ring
        _ = C_sm_lin * (C₁ * C₂) * B * ((T ^ d / T) * T ^ α_hi) := by rw [h20]
        _ ≤ C_sm_lin * (C₁ * C₂) * B * T ^ ((d : ℝ) - γ) :=
            mul_le_mul_of_nonneg_left hTcomb (mul_nonneg (mul_nonneg hCsm_nn (mul_nonneg hC1_nn hC2_nn)) hB)
    have hbg_eq : 5 * M_bg = C_bg_lin * (C₁ * C₂) * B * T ^ ((d : ℝ) - γ) := by dsimp only [M_bg, C_bg_lin]; ring
    exact hsplit.trans ((add_le_add hsm_le hbg_eq.le).trans_eq (by ring))
  have hBT_nn : 0 ≤ B * T ^ ((d : ℝ) - γ) := mul_nonneg hB (Real.rpow_nonneg hT_pos.le _)
  calc |ptsDoubleOn d N N N x x E₁ E₂ K_sh_tr + ∑ k ∈ Finset.range K_lin, ptsDoubleOn d N N N x x E₁ E₂ (K_shell k)|
      ≤ |ptsDoubleOn d N N N x x E₁ E₂ K_sh_tr| + |∑ k ∈ Finset.range K_lin, ptsDoubleOn d N N N x x E₁ E₂ (K_shell k)| := abs_add_le _ _
    _ ≤ C_sh_lin * B * T ^ ((d : ℝ) - γ) + (C_sm_lin + C_bg_lin) * (C₁ * C₂) * B * T ^ ((d : ℝ) - γ) :=
        (add_le_add hshort_bd hshells_tot)
    _ ≤ C_sh_lin * (1 + C₁ * C₂) * B * T ^ ((d : ℝ) - γ) + (C_sm_lin + C_bg_lin) * (1 + C₁ * C₂) * B * T ^ ((d : ℝ) - γ) := by
        have h1 : C_sh_lin * (1 * (B * T ^ ((d : ℝ) - γ))) ≤ C_sh_lin * ((1 + C₁ * C₂) * (B * T ^ ((d : ℝ) - γ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1CC hBT_nn) hCsh_nn
        have h2 : (C_sm_lin + C_bg_lin) * ((C₁ * C₂) * (B * T ^ ((d : ℝ) - γ))) ≤
            (C_sm_lin + C_bg_lin) * ((1 + C₁ * C₂) * (B * T ^ ((d : ℝ) - γ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCC_le hBT_nn) (add_nonneg hCsm_nn hCbg_nn)
        linarith only [h1, h2]
    _ = (C_sh_lin + C_sm_lin + C_bg_lin) * ((1 + C₁ * C₂) * B * T ^ ((d : ℝ) - γ)) := by ring
    _ ≤ C_lin * ((1 + C₁ * C₂) * B * T ^ ((d : ℝ) - γ)) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_lin]; linarith only [])
          (mul_nonneg (mul_nonneg (by linarith only [h1CC]) hB) (Real.rpow_nonneg hT_pos.le _))
    _ = C_lin * (1 + C₁ * C₂) * B * T ^ ((d : ℝ) - γ) := by ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part5StressRecursion
