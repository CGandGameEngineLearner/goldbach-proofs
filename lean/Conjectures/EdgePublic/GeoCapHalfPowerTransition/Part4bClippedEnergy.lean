import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bRepair

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

/-! ## Section 3: Master Competitor Energy Comparison Theorem (S5) -/

private lemma farTailPot_continuous {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {s W : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (x : Fin N → S d) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    Continuous (fun w : S d => farTailPot N x s W (R • (w : Amb d))) := by
  intro R
  have hR_pos : 0 < R := scaleR_pos hN
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  set M_R : ℕ := Nat.clog 2 (Nat.ceil (3 * R)) + 1
  have h3R_le : 3 * R ≤ (2 : ℝ) ^ M_R := by
    have h1 : Nat.ceil (3 * R) ≤ 2 ^ (Nat.clog 2 (Nat.ceil (3 * R))) := Nat.le_pow_clog (by norm_num) _
    have h2 : (3 * R : ℝ) ≤ ((2 ^ (Nat.clog 2 (Nat.ceil (3 * R))) : ℕ) : ℝ) :=
      (Nat.le_ceil (3 * R)).trans (by exact_mod_cast h1)
    have h3 : ((2 ^ (Nat.clog 2 (Nat.ceil (3 * R))) : ℕ) : ℝ) ≤ (2 : ℝ) ^ M_R := by
      dsimp only [M_R]; push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    linarith
  have hLM : dyadicN W ≤ M_R := by
    have h2L : (2 : ℝ) ^ (dyadicN W) ≤ 32 * W := dyadicN_le hW1
    have h32 : 32 * W ≤ R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
    by_contra hgt; push Not at hgt
    have h1 : (2 : ℝ) ^ M_R < (2 : ℝ) ^ (dyadicN W) := pow_lt_pow_right₀ (by norm_num) hgt
    linarith
  have hfun_eq : (fun w : S d => farTailPot N x s W (R • (w : Amb d))) =
      fun w : S d => ∑ k ∈ Finset.Ico (dyadicN W) M_R,
        ((∑ i : Fin N, rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - R • (x i : Amb d))) -
          (N : ℝ) * ∫ y : S d, rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - R • (y : Amb d)) ∂(sigma d)) := by
    ext w
    have hpt : ∀ y : S d, farTailK s W (R • (w : Amb d)) (R • (y : Amb d)) =
        ∑ k ∈ Finset.Ico (dyadicN W) M_R, rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - R • (y : Amb d)) := fun y => by
      have hdist : ‖R • (w : Amb d) - R • (y : Amb d)‖ ≤ (2 : ℝ) ^ M_R := by
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
        have h2 := norm_sub_le_two_on_sphere w y; nlinarith
      exact riesz_tail_telescoping hLM hdist
    have hint_k : ∀ k ∈ Finset.Ico (dyadicN W) M_R,
        Integrable (fun y : S d => rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - R • (y : Amb d))) (sigma d) :=
      fun k _ => ((rieszShellK_contDiff (by positivity)).continuous.comp
        (continuous_const.sub (continuous_subtype_val.const_smul R))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum1 : (∑ i : Fin N, farTailK s W (R • (w : Amb d)) (R • (x i : Amb d))) =
        ∑ k ∈ Finset.Ico (dyadicN W) M_R, ∑ i : Fin N,
          rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - R • (x i : Amb d)) := by
      rw [Finset.sum_congr rfl fun i _ => hpt (x i), Finset.sum_comm]
    have hint1 : (∫ y : S d, farTailK s W (R • (w : Amb d)) (R • (y : Amb d)) ∂(sigma d)) =
        ∑ k ∈ Finset.Ico (dyadicN W) M_R,
          ∫ y : S d, rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - R • (y : Amb d)) ∂(sigma d) := by
      rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ hint_k]
    change (∑ i : Fin N, farTailK s W (R • (w : Amb d)) (R • (x i : Amb d))) -
        (N : ℝ) * (∫ y : S d, farTailK s W (R • (w : Amb d)) (R • (y : Amb d)) ∂(sigma d)) = _
    rw [hsum1, hint1, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [hfun_eq]
  refine continuous_finsetSum _ fun k _ => ?_
  have hK_c : Continuous (rieszShellK (d := d) s ((2 : ℝ) ^ (k + 1))) :=
    (rieszShellK_contDiff (by positivity)).continuous
  have hsum_c : Continuous (fun w : S d =>
      ∑ i : Fin N, rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - R • (x i : Amb d))) :=
    continuous_finsetSum _ fun i _ =>
      hK_c.comp ((continuous_subtype_val.const_smul R).sub continuous_const)
  have hint_c : Continuous (fun w : S d =>
      ∫ y : S d, rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - R • (y : Amb d)) ∂(sigma d)) := by
    obtain ⟨C_r, _, hr_bd⟩ := rieszShellK_iteratedFDeriv_bound (d := d) s 0
    exact continuous_of_dominated
      (fun w => (hK_c.comp (continuous_const.sub (continuous_subtype_val.const_smul R))).aestronglyMeasurable)
      (fun w => Eventually.of_forall fun y => by
        have h0 := hr_bd (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1)) 0 le_rfl (R • (w : Amb d) - R • (y : Amb d))
        simpa [norm_iteratedFDeriv_zero] using h0)
      (integrable_const _)
      (Eventually.of_forall fun y => hK_c.comp ((continuous_subtype_val.const_smul R).sub continuous_const))
  exact hsum_c.sub (continuous_const.mul hint_c)

private lemma localEnergy_empty_sub_singleton {d N : ℕ} {s : ℝ} {D : Set (Amb d)}
    (pts : Fin 1 → S d) (hmem : ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts 0 : Amb d) ∈ D)
    (P_ext0 : Amb d → ℝ) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    (localEnergy d N 0 Fin.elim0 D s + 2 * ptsEvalOn d N 0 Fin.elim0 D P_ext0) -
    (localEnergy d N 1 pts D s + 2 * ptsEvalOn d N 1 pts D P_ext0) =
      2 * ((N : ℝ) * ∫ w : S d, D.indicator (fun b => ‖R • (pts 0 : Amb d) - b‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d)) - 2 * P_ext0 (R • (pts 0 : Amb d)) := by
  intro R
  have hsymm : (∫ w : S d, D.indicator (fun a => ‖a - R • (pts 0 : Amb d)‖ ^ (-s)) (R • (w : Amb d)) ∂(sigma d)) =
      ∫ w : S d, D.indicator (fun b => ‖R • (pts 0 : Amb d) - b‖ ^ (-s)) (R • (w : Amb d)) ∂(sigma d) :=
    integral_congr_ae (Eventually.of_forall fun w => by
      dsimp only
      by_cases hw : R • (w : Amb d) ∈ D
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, norm_sub_rev]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw])
  have hm0 : R • (pts 0 : Amb d) ∈ D := hmem
  unfold localEnergy ptsDoubleOn ptsEvalOn; dsimp only
  simp only [Fin.sum_univ_zero, Fin.sum_univ_one, ne_eq, not_true_eq_false, false_and, ite_false]
  rw [Set.indicator_of_mem hm0, Set.indicator_of_mem hm0, Set.indicator_of_mem hm0, hsymm]
  ring

private lemma localEnergy_finCongr {d N m₁ m₂ : ℕ} (h : m₁ = m₂) (pts : Fin m₁ → S d)
    (D : Set (Amb d)) (s : ℝ) (P_ext0 : Amb d → ℝ) :
    localEnergy d N m₁ pts D s + 2 * ptsEvalOn d N m₁ pts D P_ext0 =
      localEnergy d N m₂ (fun k => pts (finCongr h.symm k)) D s +
        2 * ptsEvalOn d N m₂ (fun k => pts (finCongr h.symm k)) D P_ext0 := by
  subst h; rfl

private lemma competitor_repair_del_core {d N n m : ℕ} {s p : ℝ}
    (hs_pos : 0 < s) (hp_pos : 0 < p)
    {W c_vol C_cnt C_cap C_Z C_pot C_sum C_int C_sh_pot C_cmp C_far W₀ C_del_rb C_add_rb C_del_r2 C_add_r2 b : ℝ}
    (hW1 : 1 ≤ W) (hc_vol : 0 < c_vol) (hC_cnt : 0 ≤ C_cnt) (hC_cap : 0 < C_cap)
    (hCZ : 0 ≤ C_Z) (hC_pot : 0 < C_pot) (hC_sum : 0 < C_sum) (hC_int : 0 < C_int)
    (hC_sh_pot : 0 < C_sh_pot) (hC_cmp : 0 < C_cmp) (hC_far : 0 < C_far) (hb_ge1 : 1 ≤ b)
    (hW0_def : W₀ = max 1 (max ((4 * C_cnt / c_vol) ^ (1 / p)) ((4 / c_vol) ^ (1 / (d : ℝ)))))
    (hCdel_rb_def : C_del_rb = 2 * (C_pot + (C_sum + C_int + C_sh_pot * C_cmp) + C_far))
    (hCdel_r2_def : C_del_r2 = max (4 / c_vol) (2 * W₀ ^ d) * C_cap)
    {pts : Fin n → S d} {D : Set (Amb d)} {P_ext0 : Amb d → ℝ}
    (hmn : m < n) (hinj : Function.Injective pts)
    (hmem : ∀ i : Fin n, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d) ∈ D)
    (hm_disc : |(m : ℝ) - c_vol * W ^ d| ≤ C_cnt * W ^ ((d : ℝ) - p))
    (hpot_i : ∀ i : Fin n, |ptsEvalOn d N n pts D (fun u => ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d) - u‖ ^ (-s))| ≤
      C_pot * (C_Z + 1) * b)
    (hext_i : ∀ i : Fin n, |P_ext0 (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d))| ≤
      ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) * b)
    (hQ_i : ∀ i : Fin n, (N : ℝ) * ∫ w : S d, D.indicator
      (fun u => ‖((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d) - u‖ ^ (-s))
      (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d)) ∂(sigma d) ≤ C_cap * W ^ ((d : ℝ) - s)) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let α : ℝ := (d : ℝ) - s
    let r : ℝ := |(n : ℝ) - (m : ℝ)|
    ∃ pts' : Fin m → S d, Function.Injective pts' ∧ (∀ k : Fin m, R • (pts' k : Amb d) ∈ D) ∧
      localEnergy d N m pts' D s + 2 * ptsEvalOn d N m pts' D P_ext0 ≤
        localEnergy d N n pts D s + 2 * ptsEvalOn d N n pts D P_ext0 +
          (C_Z + 1) * (max C_del_rb C_add_rb * (r * b) + max C_del_r2 C_add_r2 * (r ^ 2 * W ^ (α - (d : ℝ)))) := by
  intro R α r
  have hW_pos : 0 < W := by linarith
  have hW₀_ge1 : 1 ≤ W₀ := by rw [hW0_def]; exact le_max_left _ _
  have hr_eq : r = (n : ℝ) - (m : ℝ) := by
    dsimp only [r]
    have hmn' : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
    rw [abs_of_pos (by linarith)]
  by_cases hn2 : 2 ≤ n
  · obtain ⟨pts', hinj', hmem', hdel⟩ := repair_delete_bound hs_pos hn2 hmn hinj hmem
      (by positivity) (by positivity) (by positivity) hpot_i hext_i hQ_i
    refine ⟨pts', hinj', hmem', hdel.trans ?_⟩
    have hr_nn : 0 ≤ r := abs_nonneg _
    have hQ_term : (r * (r - 1) / ((n : ℝ) - 1)) * (C_cap * W ^ α) ≤
        C_del_r2 * (r ^ 2 * W ^ (α - (d : ℝ))) := by
      by_cases hW_big : W₀ ≤ W
      · have hW_p : (4 * C_cnt / c_vol) ≤ W ^ p := by
          have h1 : (4 * C_cnt / c_vol) ^ (1 / p) ≤ W :=
            (le_max_left _ _).trans ((le_max_right _ _).trans (hW0_def ▸ hW_big))
          have h2 := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h2
        have hdisc_le : C_cnt * W ^ ((d : ℝ) - p) ≤ (c_vol / 4) * W ^ d := by
          have hWp_split : W ^ d = W ^ ((d : ℝ) - p) * W ^ p := by
            rw [← Real.rpow_add hW_pos, ← Real.rpow_natCast]; congr 1; ring
          rw [hWp_split]
          have h4 : C_cnt ≤ (c_vol / 4) * W ^ p := by
            rw [div_le_iff₀ hc_vol] at hW_p; linarith
          exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by ring)
        have hm_ge : (c_vol / 2) * W ^ d ≤ (m : ℝ) := by
          linarith [(abs_le.mp hm_disc).1, hdisc_le]
        have hn1_ge : (c_vol / 4) * W ^ d ≤ (n : ℝ) - 1 := by
          have hmn_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
          have hW_pos_d : 0 < W ^ d := pow_pos hW_pos d
          have : (c_vol / 4) * W ^ d ≤ (c_vol / 2) * W ^ d :=
            mul_le_mul_of_nonneg_right (by linarith) hW_pos_d.le
          linarith
        have hrr1 : r * (r - 1) ≤ r ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hr_nn
        have hdiv_le : r * (r - 1) / ((n : ℝ) - 1) ≤ (4 / c_vol) * r ^ 2 * W ^ (-(d : ℝ)) := by
          have hinv : ((n : ℝ) - 1)⁻¹ ≤ ((c_vol / 4) * W ^ d)⁻¹ :=
            inv_anti₀ (by positivity) hn1_ge
          have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have h1 : r * (r - 1) / ((n : ℝ) - 1) ≤ r ^ 2 * ((c_vol / 4) * W ^ d)⁻¹ := by
            rw [div_eq_mul_inv]
            exact mul_le_mul hrr1 hinv (inv_nonneg.mpr (by linarith)) (sq_nonneg r)
          refine h1.trans_eq ?_
          rw [mul_inv, ← Real.rpow_natCast W d, ← Real.rpow_neg hW_pos.le]; field_simp [hc_vol.ne']
        have hpow : W ^ (-(d : ℝ)) * W ^ α = W ^ (α - (d : ℝ)) := by
          rw [← Real.rpow_add hW_pos]; congr 1; ring
        have hle_c : (4 / c_vol) * C_cap ≤ C_del_r2 := by
          rw [hCdel_r2_def]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hC_cap.le
        calc (r * (r - 1) / ((n : ℝ) - 1)) * (C_cap * W ^ α)
            ≤ ((4 / c_vol) * r ^ 2 * W ^ (-(d : ℝ))) * (C_cap * W ^ α) :=
              mul_le_mul_of_nonneg_right hdiv_le (by positivity)
          _ = ((4 / c_vol) * C_cap) * (r ^ 2 * (W ^ (-(d : ℝ)) * W ^ α)) := by ring
          _ = ((4 / c_vol) * C_cap) * (r ^ 2 * W ^ (α - (d : ℝ))) := by rw [hpow]
          _ ≤ C_del_r2 * (r ^ 2 * W ^ (α - (d : ℝ))) :=
              mul_le_mul_of_nonneg_right hle_c (by positivity)
      · push Not at hW_big
        have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
        have hr_ge1 : 1 ≤ r := by rw [hr_eq]; linarith
        have hr1_le : r - 1 ≤ (n : ℝ) - 1 := by rw [hr_eq]; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hdiv_le : r * (r - 1) / ((n : ℝ) - 1) ≤ r ^ 2 := by
          have h1 : (r - 1) / ((n : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr hr1_le
          calc r * (r - 1) / ((n : ℝ) - 1) = r * ((r - 1) / ((n : ℝ) - 1)) := by ring
            _ ≤ r * 1 := mul_le_mul_of_nonneg_left h1 hr_nn
            _ ≤ r * r := mul_le_mul_of_nonneg_left hr_ge1 hr_nn
            _ = r ^ 2 := (sq r).symm
        have hW_pow : W ^ α ≤ W₀ ^ d * W ^ (α - (d : ℝ)) := by
          have h1 : W ^ α = W ^ d * W ^ (α - (d : ℝ)) := by
            rw [← Real.rpow_natCast W d, ← Real.rpow_add hW_pos]; congr 1; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW_pos.le hW_big.le d) (by positivity)
        have hle_c : W₀ ^ d * C_cap ≤ C_del_r2 := by
          rw [hCdel_r2_def]
          exact mul_le_mul_of_nonneg_right
            ((le_mul_of_one_le_left (pow_nonneg (by linarith : 0 ≤ W₀) d) (by norm_num : (1 : ℝ) ≤ 2)).trans (le_max_right _ _))
            hC_cap.le
        calc (r * (r - 1) / ((n : ℝ) - 1)) * (C_cap * W ^ α)
            ≤ r ^ 2 * (C_cap * (W₀ ^ d * W ^ (α - (d : ℝ)))) :=
              mul_le_mul hdiv_le (mul_le_mul_of_nonneg_left hW_pow hC_cap.le) (by positivity) (sq_nonneg r)
          _ = (W₀ ^ d * C_cap) * (r ^ 2 * W ^ (α - (d : ℝ))) := by ring
          _ ≤ C_del_r2 * (r ^ 2 * W ^ (α - (d : ℝ))) := mul_le_mul_of_nonneg_right hle_c (by positivity)
    have h1 : 2 * r * (C_pot * (C_Z + 1) * b + ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) * b) ≤
        (C_Z + 1) * (C_del_rb * (r * b)) := by
      rw [hCdel_rb_def]
      have h1a : ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) * 1 ≤
          ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) * (C_Z + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h1b : C_pot * (C_Z + 1) + ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) ≤
          (C_Z + 1) * (C_pot + (C_sum + C_int + C_sh_pot * C_cmp) + C_far) := by linarith
      calc 2 * r * (C_pot * (C_Z + 1) * b + ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) * b)
          = (C_pot * (C_Z + 1) + ((C_sum + C_int + C_sh_pot * C_cmp) + C_far)) * (2 * (r * b)) := by ring
        _ ≤ ((C_Z + 1) * (C_pot + (C_sum + C_int + C_sh_pot * C_cmp) + C_far)) * (2 * (r * b)) :=
            mul_le_mul_of_nonneg_right h1b (by positivity)
        _ = (C_Z + 1) * (2 * (C_pot + (C_sum + C_int + C_sh_pot * C_cmp) + C_far) * (r * b)) := by ring
    have h2 : C_del_r2 * (r ^ 2 * W ^ (α - (d : ℝ))) ≤
        (C_Z + 1) * (C_del_r2 * (r ^ 2 * W ^ (α - (d : ℝ)))) :=
      le_mul_of_one_le_left (by rw [hCdel_r2_def]; positivity) (by linarith)
    have h3 : C_del_rb ≤ max C_del_rb C_add_rb := le_max_left _ _
    have h4 : C_del_r2 ≤ max C_del_r2 C_add_r2 := le_max_left _ _
    have hrb_nn : 0 ≤ r * b := by positivity
    have hr2_nn : 0 ≤ r ^ 2 * W ^ (α - (d : ℝ)) := by positivity
    have h3' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hrb_nn) (by linarith : 0 ≤ C_Z + 1)
    have h4' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hr2_nn) (by linarith : 0 ≤ C_Z + 1)
    rw [← hr_eq] at hdel ⊢; linarith
  · have hn1 : n = 1 := by omega
    have hm0 : m = 0 := by omega
    have hW_lt_W0 : W < W₀ := by
      by_contra hge; push Not at hge
      have hW_p : (4 * C_cnt / c_vol) ≤ W ^ p := by
        have h1 : (4 * C_cnt / c_vol) ^ (1 / p) ≤ W :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (hW0_def ▸ hge))
        have h2 := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h2
      have hdisc_le : C_cnt * W ^ ((d : ℝ) - p) ≤ (c_vol / 4) * W ^ d := by
        have hWp_split : W ^ d = W ^ ((d : ℝ) - p) * W ^ p := by
          rw [← Real.rpow_add hW_pos, ← Real.rpow_natCast]; congr 1; ring
        rw [hWp_split]
        have h4 : C_cnt ≤ (c_vol / 4) * W ^ p := by rw [div_le_iff₀ hc_vol] at hW_p; linarith
        exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by ring)
      have hm_ge : (c_vol / 2) * W ^ d ≤ (m : ℝ) := by linarith [(abs_le.mp hm_disc).1, hdisc_le]
      rw [hm0, Nat.cast_zero] at hm_ge
      have hpos_m : 0 < (c_vol / 2) * W ^ d := by positivity
      linarith
    let pts' : Fin m → S d := fun k => Fin.elim0 (hm0 ▸ k)
    refine ⟨pts', fun k => Fin.elim0 (hm0 ▸ k), fun k => Fin.elim0 (hm0 ▸ k), ?_⟩
    have hdiff_01 : (localEnergy d N m pts' D s + 2 * ptsEvalOn d N m pts' D P_ext0) -
        (localEnergy d N n pts D s + 2 * ptsEvalOn d N n pts D P_ext0) =
        2 * ((N : ℝ) * ∫ w : S d, D.indicator (fun u => ‖R • (pts ⟨0, by omega⟩ : Amb d) - u‖ ^ (-s))
          (R • (w : Amb d)) ∂(sigma d)) - 2 * P_ext0 (R • (pts ⟨0, by omega⟩ : Amb d)) := by
      have hL := localEnergy_finCongr (N := N) hm0 pts' D s P_ext0
      have hL0 : (fun k : Fin 0 => pts' (finCongr hm0.symm k)) = Fin.elim0 := funext fun k => Fin.elim0 k
      rw [hL0] at hL
      have hR_eq := localEnergy_finCongr (N := N) hn1 pts D s P_ext0
      let pts1 : Fin 1 → S d := fun k => pts (finCongr hn1.symm k)
      have hpt0 : pts1 0 = pts ⟨0, by omega⟩ := rfl
      have h1 := localEnergy_empty_sub_singleton (N := N) (s := s) pts1 (by rw [hpt0]; exact hmem ⟨0, by omega⟩) P_ext0
      dsimp only at h1
      rw [hpt0] at h1
      rw [hL, hR_eq]
      exact h1
    have hr1 : r = 1 := by rw [hr_eq, hn1, hm0]; norm_num
    have hQ0 : (N : ℝ) * ∫ w : S d, D.indicator (fun u => ‖R • (pts ⟨0, by omega⟩ : Amb d) - u‖ ^ (-s))
        (R • (w : Amb d)) ∂(sigma d) ≤ C_cap * W ^ α := hQ_i ⟨0, by omega⟩
    have hE0 : |P_ext0 (R • (pts ⟨0, by omega⟩ : Amb d))| ≤ ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) * b :=
      hext_i ⟨0, by omega⟩
    have hW_pow : W ^ α ≤ W₀ ^ d * W ^ (α - (d : ℝ)) := by
      have h1 : W ^ α = W ^ d * W ^ (α - (d : ℝ)) := by
        rw [← Real.rpow_natCast W d, ← Real.rpow_add hW_pos]; congr 1; ring
      rw [h1]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hW_pos.le hW_lt_W0.le d) (by positivity)
    have hle_r2 : 2 * W₀ ^ d * C_cap ≤ max C_del_r2 C_add_r2 := by
      have : 2 * W₀ ^ d * C_cap ≤ C_del_r2 := by
        rw [hCdel_r2_def]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hC_cap.le
      exact this.trans (le_max_left _ _)
    have hle_rb : 2 * ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) ≤ max C_del_rb C_add_rb := by
      have : 2 * ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) ≤ C_del_rb := by rw [hCdel_rb_def]; linarith
      exact this.trans (le_max_left _ _)
    have hbound_01 : 2 * (C_cap * W ^ α) + 2 * (((C_sum + C_int + C_sh_pot * C_cmp) + C_far) * b) ≤
        (C_Z + 1) * (max C_del_rb C_add_rb * (r * b) + max C_del_r2 C_add_r2 * (r ^ 2 * W ^ (α - (d : ℝ)))) := by
      rw [hr1, one_mul, one_pow, one_mul]
      have h1 : 2 * (C_cap * W ^ α) ≤ max C_del_r2 C_add_r2 * W ^ (α - (d : ℝ)) := by
        calc 2 * (C_cap * W ^ α) ≤ 2 * (C_cap * (W₀ ^ d * W ^ (α - (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_pow hC_cap.le) (by norm_num)
          _ = (2 * W₀ ^ d * C_cap) * W ^ (α - (d : ℝ)) := by ring
          _ ≤ max C_del_r2 C_add_r2 * W ^ (α - (d : ℝ)) :=
              mul_le_mul_of_nonneg_right hle_r2 (by positivity)
      have h2 : 2 * (((C_sum + C_int + C_sh_pot * C_cmp) + C_far) * b) ≤ max C_del_rb C_add_rb * b := by
        have := mul_le_mul_of_nonneg_right hle_rb (by linarith : 0 ≤ b); linarith
      have hnn : 0 ≤ max C_del_rb C_add_rb * b + max C_del_r2 C_add_r2 * W ^ (α - (d : ℝ)) := by
        have hrb_p : 0 ≤ max C_del_rb C_add_rb := le_trans (by positivity) hle_rb
        have hr2_p : 0 ≤ max C_del_r2 C_add_r2 := le_trans (by positivity) hle_r2
        positivity
      rw [add_comm]
      exact (add_le_add h2 h1).trans (le_mul_of_one_le_left hnn (by linarith : 1 ≤ C_Z + 1))
    linarith [abs_le.mp hE0, hdiff_01, hQ0, hbound_01]

private lemma competitor_repair_add_dom {d N n m_ord : ℕ} {s p c_sep C_cov C_sc : ℝ}
    (hd : 2 ≤ d) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    {x : Fin N → S d} (hcfg : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    {pts : Fin n → S d} {C_Z C_cmp C_sh_pot C_far : ℝ}
    (hC_far : 0 < C_far)
    (hmem : ∀ i : Fin n, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d) ∈ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)
    (hEZ : HasClippedCount d N n pts p m_ord C_Z (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W))
    (hEx_c : HasClippedCount d N N x p m_ord C_cmp (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)ᶜ)
    (hsh_pot_bd : ∀ {N' n' : ℕ}, 2 ≤ N' → ∀ {pts' : Fin n' → S d} {C_E : ℝ} {E : Set (Amb d)},
      HasClippedCount d N' n' pts' p m_ord C_E E → ∀ {W' : ℝ}, 1 ≤ W' → 64 * W' ≤ 3 * (N' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) →
      ∀ (a : S d), let R' : ℝ := (N' : ℝ) ^ ((1 : ℝ) / (d : ℝ));
        |ptsEvalOn d N' n' pts' E (fun u => ∑ k ∈ Finset.range (dyadicN W'), rieszShellK s ((2 : ℝ) ^ (k + 1)) (R' • (a : Amb d) - u))| ≤
          C_sh_pot * C_E * logFactor p ((d : ℝ) - s) W')
    (hfar_osc : ∀ a : Amb d, ‖a - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ 2 * W →
      |farTailPot N x s W a - farTailPot N x s W (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z)| ≤ C_far * W ^ (((d : ℝ) - s) - p))
    (w : S d) (hwD : ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d) ∈ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let D : Set (Amb d) := eaBall d z U R W
    let K_near : Amb d → Amb d → ℝ := fun a u => stressChi (‖a - u‖ / (2 : ℝ) ^ (dyadicN W)) * ‖a - u‖ ^ (-s)
    let J_out4 : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
      R • (x j : Amb d) ∈ Dᶜ ∧ ‖R • (x j : Amb d) - R • z‖ ≤ 4 * W)
    ptsEvalOn d N n pts D (fun u => ‖R • (w : Amb d) - u‖ ^ (-s)) +
      (ptsEvalOn d N N x Dᶜ (K_near (R • (w : Amb d))) + (farTailPot N x s W (R • (w : Amb d)) - farTailPot N x s W (R • z))) ≤
      (∑ i : Fin n, shortRieszK s (R • (w : Amb d) - R • (pts i : Amb d))) +
      (∑ j ∈ J_out4, shortRieszK s (R • (w : Amb d) - R • (x j : Amb d))) +
      (C_sh_pot * C_Z + C_sh_pot * C_cmp + C_far) * logFactor p ((d : ℝ) - s) W := by
  intro R D K_near J_out4
  change ∀ i : Fin n, R • (pts i : Amb d) ∈ D at hmem
  change R • (w : Amb d) ∈ D at hwD
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have h64W : 64 * W ≤ 3 * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hD_meas : MeasurableSet D := hEZ.1
  have hD_2W : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => by
    change y ∈ eaBall d z U R W at hy; rw [eaBall_eq_ellipsoidCut_zero] at hy
    exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 hy
  set b : ℝ := logFactor p ((d : ℝ) - s) W
  have hb_ge1 : 1 ≤ b := by
    dsimp only [b]; unfold logFactor; split_ifs
    · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * W by linarith)]
    · exact le_rfl
  have hpt_K : K_near (R • (w : Amb d)) = fun u =>
      shortRieszK s (R • (w : Amb d) - u) +
        ∑ k ∈ Finset.range (dyadicN W), rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - u) := by
    ext u; dsimp only [K_near]; unfold shortRieszK rieszShellK
    rw [← Finset.sum_mul, ← add_mul, shellBump_telescoping ‖R • (w : Amb d) - u‖ (dyadicN W)]
  have h_D_eq : ptsEvalOn d N n pts D (fun u => ‖R • (w : Amb d) - u‖ ^ (-s)) =
      ptsEvalOn d N n pts D (K_near (R • (w : Amb d))) := by
    refine ptsEvalOn_congr fun y hy => ?_
    dsimp only [K_near]
    have hdist : ‖R • (w : Amb d) - R • (y : Amb d)‖ ≤ (2 : ℝ) ^ (dyadicN W) := by
      have htri := norm_sub_le (R • (w : Amb d) - R • z) (R • (y : Amb d) - R • z)
      have hsub : R • (w : Amb d) - R • z - (R • (y : Amb d) - R • z) =
          R • (w : Amb d) - R • (y : Amb d) := by abel
      rw [hsub] at htri; linarith [hD_2W _ hwD, hD_2W _ hy, dyadicN_ge hW1]
    rw [stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hdist), one_mul]
  have hsh_D : Integrable (fun y : S d => D.indicator (fun u => shortRieszK s (R • (w : Amb d) - u))
      (R • (y : Amb d))) (sigma d) :=
    (integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd MeasurableSet.univ hD_meas
      (K := fun u v => shortRieszK s (u - v))
      ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
      zero_le_one (fun u v => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).1 w
  have hsum_D : Integrable (fun y : S d => D.indicator (fun u =>
      ∑ k ∈ Finset.range (dyadicN W), rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - u))
      (R • (y : Amb d))) (sigma d) :=
    integrable_ite_sigma (N := N) hD_meas (continuous_finsetSum _ fun k _ =>
      (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_const.sub continuous_id))
  have hsh_Dc : Integrable (fun y : S d => Dᶜ.indicator (fun u => shortRieszK s (R • (w : Amb d) - u))
      (R • (y : Amb d))) (sigma d) :=
    (integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd MeasurableSet.univ hD_meas.compl
      (K := fun u v => shortRieszK s (u - v))
      ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
      zero_le_one (fun u v => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).1 w
  have hsum_Dc : Integrable (fun y : S d => Dᶜ.indicator (fun u =>
      ∑ k ∈ Finset.range (dyadicN W), rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - u))
      (R • (y : Amb d))) (sigma d) :=
    integrable_ite_sigma (N := N) hD_meas.compl (continuous_finsetSum _ fun k _ =>
      (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_const.sub continuous_id))
  have ht1 : ptsEvalOn d N n pts D (fun u => shortRieszK s (R • (w : Amb d) - u)) ≤
      ∑ i : Fin n, shortRieszK s (R • (w : Amb d) - R • (pts i : Amb d)) := by
    unfold ptsEvalOn; dsimp only
    have hnn : 0 ≤ (N : ℝ) * ∫ y : S d, D.indicator (fun u => shortRieszK s (R • (w : Amb d) - u))
        (R • (y : Amb d)) ∂(sigma d) :=
      mul_nonneg (Nat.cast_nonneg N) (integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _)
    have hs_eq : (∑ i : Fin n, D.indicator (fun u => shortRieszK s (R • (w : Amb d) - u)) (R • (pts i : Amb d))) =
        ∑ i : Fin n, shortRieszK s (R • (w : Amb d) - R • (pts i : Amb d)) :=
      Finset.sum_congr rfl fun i _ => Set.indicator_of_mem (hmem i) _
    linarith
  have ht2 : ptsEvalOn d N n pts D (fun u => ∑ k ∈ Finset.range (dyadicN W),
      rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - u)) ≤ C_sh_pot * C_Z * b :=
    (le_abs_self _).trans (hsh_pot_bd hcfg.hN hEZ hW1 h64W w)
  have ht3 : ptsEvalOn d N N x Dᶜ (fun u => shortRieszK s (R • (w : Amb d) - u)) ≤
      ∑ j ∈ J_out4, shortRieszK s (R • (w : Amb d) - R • (x j : Amb d)) := by
    unfold ptsEvalOn; dsimp only
    have hnn : 0 ≤ (N : ℝ) * ∫ y : S d, Dᶜ.indicator (fun u => shortRieszK s (R • (w : Amb d) - u))
        (R • (y : Amb d)) ∂(sigma d) :=
      mul_nonneg (Nat.cast_nonneg N) (integral_nonneg fun y => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _)
    have hs_eq : (∑ j : Fin N, Dᶜ.indicator (fun u => shortRieszK s (R • (w : Amb d) - u)) (R • (x j : Amb d))) =
        ∑ j ∈ J_out4, shortRieszK s (R • (w : Amb d) - R • (x j : Amb d)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : R • (x j : Amb d) ∈ Dᶜ
      · rw [Set.indicator_of_mem hj]
        by_cases h4 : ‖R • (x j : Amb d) - R • z‖ ≤ 4 * W
        · simp only [hj, h4, and_self, ite_true]
        · push Not at h4
          simp only [hj, not_le.mpr h4, and_false, ite_false]
          have h2 : 2 ≤ ‖R • (w : Amb d) - R • (x j : Amb d)‖ := by
            have htri := norm_add_le (R • (x j : Amb d) - R • (w : Amb d)) (R • (w : Amb d) - R • z)
            rw [sub_add_sub_cancel, norm_sub_rev (R • (x j : Amb d)) (R • (w : Amb d))] at htri
            linarith [hD_2W _ hwD, hW1]
          exact shortRieszK_zero_of_two_le s h2
      · rw [Set.indicator_of_notMem hj]; simp only [hj, false_and, ite_false]
    linarith
  have ht4 : ptsEvalOn d N N x Dᶜ (fun u => ∑ k ∈ Finset.range (dyadicN W),
      rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - u)) ≤ C_sh_pot * C_cmp * b :=
    (le_abs_self _).trans (hsh_pot_bd hcfg.hN hEx_c hW1 h64W w)
  have ht5 : farTailPot N x s W (R • (w : Amb d)) - farTailPot N x s W (R • z) ≤ C_far * b := by
    have hosc := (le_abs_self _).trans (hfar_osc (R • (w : Amb d)) (hD_2W _ hwD))
    have hW_le1 : W ^ (((d : ℝ) - s) - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hW1 (by linarith)
    calc farTailPot N x s W (R • (w : Amb d)) - farTailPot N x s W (R • z)
        ≤ C_far * W ^ (((d : ℝ) - s) - p) := hosc
      _ ≤ C_far * 1 := mul_le_mul_of_nonneg_left hW_le1 hC_far.le
      _ ≤ C_far * b := mul_le_mul_of_nonneg_left hb_ge1 hC_far.le
  have h_D_split : ptsEvalOn d N n pts D (fun u => ‖R • (w : Amb d) - u‖ ^ (-s)) =
      ptsEvalOn d N n pts D (fun u => shortRieszK s (R • (w : Amb d) - u)) +
      ptsEvalOn d N n pts D (fun u => ∑ k ∈ Finset.range (dyadicN W),
        rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - u)) := by
    rw [h_D_eq, hpt_K, ptsEvalOn_add hsh_D hsum_D]
  have h_Dc_split : ptsEvalOn d N N x Dᶜ (K_near (R • (w : Amb d))) =
      ptsEvalOn d N N x Dᶜ (fun u => shortRieszK s (R • (w : Amb d) - u)) +
      ptsEvalOn d N N x Dᶜ (fun u => ∑ k ∈ Finset.range (dyadicN W),
        rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (w : Amb d) - u)) := by
    rw [hpt_K, ptsEvalOn_add hsh_Dc hsum_Dc]
  rw [h_D_split, h_Dc_split]; linarith

private lemma competitor_repair_add_case {d N n m m_ord : ℕ} {s p c_sep C_cov C_sc : ℝ}
    (hd : 2 ≤ d) (hs_pos : 0 < s) (hsd : s < (d : ℝ)) (hp_lo : (d : ℝ) - s ≤ p)
    {x : Fin N → S d} (hcfg : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW1 : 1 ≤ W)
    (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    {pts : Fin n → S d} {C_Z C_cmp c_vol C_cnt C_cap C_sh_pot C_int C_pk C_far r_c C_m_rat C_out_rat C_add_rb C_add_r2 C_del_rb C_del_r2 : ℝ}
    (hc_vol : 0 < c_vol) (hC_cnt : 0 ≤ C_cnt) (hC_cap : 0 < C_cap) (hC_sh_pot : 0 < C_sh_pot)
    (hC_int : 0 < C_int) (hC_far : 0 < C_far) (hrc_pos : 0 < r_c)
    (hrc_def : r_c = min c_sep 1)
    (hCcap_def : C_cap = ((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹ * (4 : ℝ) ^ ((d : ℝ) - s))
    (hCm_def : C_m_rat = 1 + C_cnt / c_vol)
    (hCout_def : C_out_rat = C_pk * (4 / r_c) ^ d / c_vol)
    (hCadd_rb_def : C_add_rb = 2 * (C_m_rat * C_int + C_sh_pot + C_out_rat * C_int + C_sh_pot * C_cmp + C_far))
    (hCadd_r2_def : C_add_r2 = C_cap / c_vol)
    (hinj : Function.Injective pts)
    (hmem : ∀ i : Fin n, ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (pts i : Amb d) ∈ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)
    (hEZ : HasClippedCount d N n pts p m_ord C_Z (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W))
    (hEx_c : HasClippedCount d N N x p m_ord C_cmp (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)ᶜ)
    (hNvol : (N : ℝ) * (sigma d).real {w : S d | ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d) ∈ eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W} = c_vol * W ^ d)
    (hm_disc : |(m : ℝ) - c_vol * W ^ d| ≤ C_cnt * W ^ ((d : ℝ) - p))
    (hsh_pot_bd : ∀ {N' n' : ℕ}, 2 ≤ N' → ∀ {pts' : Fin n' → S d} {C_E : ℝ} {E : Set (Amb d)},
      HasClippedCount d N' n' pts' p m_ord C_E E → ∀ {W' : ℝ}, 1 ≤ W' → 64 * W' ≤ 3 * (N' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) →
      ∀ (a : S d), let R' : ℝ := (N' : ℝ) ^ ((1 : ℝ) / (d : ℝ));
        |ptsEvalOn d N' n' pts' E (fun u => ∑ k ∈ Finset.range (dyadicN W'), rieszShellK s ((2 : ℝ) ^ (k + 1)) (R' • (a : Amb d) - u))| ≤
          C_sh_pot * C_E * logFactor p ((d : ℝ) - s) W')
    (hint_bd : ∀ {N' : ℕ}, 2 ≤ N' → ∀ (a : S d), let R' : ℝ := (N' : ℝ) ^ ((1 : ℝ) / (d : ℝ));
      (N' : ℝ) * ∫ y : S d, shortRieszK s (R' • (a : Amb d) - R' • (y : Amb d)) ∂(sigma d) ≤ C_int)
    (hpk_bd : ∀ (z0 : S d) (r0 R' : ℝ) (A : Finset (S d)), 0 < r0 → r0 ≤ 2 → r0 ≤ R' →
      (∀ a ∈ A, ‖(a : Amb d) - (z0 : Amb d)‖ ≤ R') → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r0 ≤ ‖(a : Amb d) - (b : Amb d)‖) →
      (A.card : ℝ) ≤ C_pk * (R' / r0) ^ d)
    (hfar_osc : ∀ a : Amb d, ‖a - ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z‖ ≤ 2 * W →
      |farTailPot N x s W a - farTailPot N x s W (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z)| ≤ C_far * W ^ (((d : ℝ) - s) - p))
    (hPnear_int : Integrable (fun w : S d => (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W).indicator
      (fun a => ptsEvalOn d N N x (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W)ᶜ
        (fun b => stressChi (‖a - b‖ / (2 : ℝ) ^ (dyadicN W)) * ‖a - b‖ ^ (-s)))
      (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d))) (sigma d))
    (hPfar_int : Integrable (fun w : S d => (eaBall d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) W).indicator
      (fun a => farTailPot N x s W a - farTailPot N x s W (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • z))
      (((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) • (w : Amb d))) (sigma d))
    (hnm : n < m) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let D : Set (Amb d) := eaBall d z U R W
    let α : ℝ := (d : ℝ) - s
    let b : ℝ := logFactor p α W
    let r : ℝ := |(n : ℝ) - (m : ℝ)|
    let K_near : Amb d → Amb d → ℝ := fun a u => stressChi (‖a - u‖ / (2 : ℝ) ^ (dyadicN W)) * ‖a - u‖ ^ (-s)
    let P_ext0 : Amb d → ℝ := fun a => ptsEvalOn d N N x Dᶜ (K_near a) + (farTailPot N x s W a - farTailPot N x s W (R • z))
    ∃ pts' : Fin m → S d, Function.Injective pts' ∧ (∀ k : Fin m, R • (pts' k : Amb d) ∈ D) ∧
      localEnergy d N m pts' D s + 2 * ptsEvalOn d N m pts' D P_ext0 ≤
        localEnergy d N n pts D s + 2 * ptsEvalOn d N n pts D P_ext0 +
          (C_Z + 1) * (max C_del_rb C_add_rb * (r * b) + max C_del_r2 C_add_r2 * (r ^ 2 * W ^ (α - (d : ℝ)))) := by
  intro R D α b r K_near P_ext0
  let P_near : Amb d → ℝ := fun a => ptsEvalOn d N N x Dᶜ (K_near a)
  let P_far0 : Amb d → ℝ := fun a => farTailPot N x s W a - farTailPot N x s W (R • z)
  have hN2 : 2 ≤ N := hcfg.hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  change ∀ i : Fin n, R • (pts i : Amb d) ∈ D at hmem
  change Integrable (fun w : S d => D.indicator P_near (R • (w : Amb d))) (sigma d) at hPnear_int
  change Integrable (fun w : S d => D.indicator P_far0 (R • (w : Amb d))) (sigma d) at hPfar_int
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hp_pos : 0 < p := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have h64W : 64 * W ≤ 3 * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hCZ : 0 ≤ C_Z := hEZ.2.1
  have hCcmp_nn : 0 ≤ C_cmp := hEx_c.2.1
  have hD_meas : MeasurableSet D := hEZ.1
  have hD_2W : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => by
    change y ∈ eaBall d z U R W at hy; rw [eaBall_eq_ellipsoidCut_zero] at hy
    exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 hy
  have hb_ge1 : 1 ≤ b := by
    dsimp only [b]; unfold logFactor; split_ifs
    · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * W by linarith)]
    · exact le_rfl
  set k : ℕ := m - n
  have hnk : n + k = m := by omega
  have hr_eq : r = (k : ℝ) := by
    dsimp only [r]
    have hlt : (n : ℝ) < (m : ℝ) := by exact_mod_cast hnm
    rw [abs_of_neg (by linarith), neg_sub, show (k : ℝ) = (m : ℝ) - (n : ℝ) by
      dsimp only [k]; rw [Nat.cast_sub hnm.le]]
  set S_D : Set (S d) := {w : S d | R • (w : Amb d) ∈ D}
  have hSD_pos : 0 < (sigma d).real S_D := by
    have h1 : 0 < c_vol * W ^ d := by positivity
    have hprod : 0 < (N : ℝ) * (sigma d).real S_D := by rw [hNvol]; exact h1
    exact pos_of_mul_pos_right hprod hN_pos.le
  have hstep_bd : ∀ a : S d, R • (a : Amb d) ∈ D →
      ∫ w in S_D, ‖R • (w : Amb d) - R • (a : Amb d)‖ ^ (-s) ∂(sigma d) ≤
        (C_add_r2 * W ^ (α - (d : ℝ))) * (sigma d).real S_D := by
    intro a haD
    have hSD_m : MeasurableSet S_D := (continuous_subtype_val.const_smul R).measurable hD_meas
    have heq_i : (∫ w in S_D, ‖R • (w : Amb d) - R • (a : Amb d)‖ ^ (-s) ∂(sigma d)) =
        ∫ w : S d, D.indicator (fun u => ‖R • (a : Amb d) - u‖ ^ (-s)) (R • (w : Amb d)) ∂(sigma d) := by
      rw [← integral_indicator hSD_m]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      by_cases hw : R • (w : Amb d) ∈ D
      · rw [Set.indicator_of_mem (show w ∈ S_D from hw), Set.indicator_of_mem hw, norm_sub_rev]
      · rw [Set.indicator_of_notMem (show w ∉ S_D from hw), Set.indicator_of_notMem hw]
    rw [heq_i]
    have hcap := eaBall_riesz_pot_bound hd hcfg.hN hsd hz hUz hW1 hWR subset_rfl hD_meas haD
    have hpow : W ^ α = W ^ (α - (d : ℝ)) * W ^ d := by
      rw [← Real.rpow_natCast W d, ← Real.rpow_add hW_pos]; congr 1; ring
    have hmul : (N : ℝ) * ((C_add_r2 * W ^ (α - (d : ℝ))) * (sigma d).real S_D) = C_cap * W ^ α := by
      calc (N : ℝ) * ((C_add_r2 * W ^ (α - (d : ℝ))) * (sigma d).real S_D)
          = C_add_r2 * W ^ (α - (d : ℝ)) * ((N : ℝ) * (sigma d).real S_D) := by ring
        _ = C_add_r2 * W ^ (α - (d : ℝ)) * (c_vol * W ^ d) := by rw [hNvol]
        _ = (C_add_r2 * c_vol) * (W ^ (α - (d : ℝ)) * W ^ d) := by ring
        _ = C_cap * W ^ α := by rw [← hpow, hCadd_r2_def]; field_simp [hc_vol.ne']
    rw [← hCcap_def] at hcap
    exact le_of_mul_le_mul_left (hcap.trans_eq hmul.symm) hN_pos
  have havg_bd : ∫ w in S_D, (ptsEvalOn d N n pts D (fun u => ‖R • (w : Amb d) - u‖ ^ (-s)) +
        P_ext0 (R • (w : Amb d))) ∂(sigma d) ≤
      ((C_Z + 1) * (C_add_rb / 2) * b) * (sigma d).real S_D := by
    have hSD_m : MeasurableSet S_D := (continuous_subtype_val.const_smul R).measurable hD_meas
    have hn_le_m : (n : ℝ) ≤ C_m_rat * (c_vol * W ^ d) := by
      have hm_le : (m : ℝ) ≤ c_vol * W ^ d + C_cnt * W ^ ((d : ℝ) - p) := by linarith [(abs_le.mp hm_disc).2]
      have hW_dp : W ^ ((d : ℝ) - p) ≤ W ^ d := by
        rw [← Real.rpow_natCast W d]
        exact Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
      have h1 : (m : ℝ) ≤ (c_vol + C_cnt) * W ^ d := by
        have := mul_le_mul_of_nonneg_left hW_dp hC_cnt; linarith
      have h2 : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm.le
      refine (h2.trans h1).trans_eq ?_; rw [hCm_def]; field_simp [hc_vol.ne']
    set J_out4 : Finset (Fin N) := Finset.univ.filter (fun j : Fin N =>
      R • (x j : Amb d) ∈ Dᶜ ∧ ‖R • (x j : Amb d) - R • z‖ ≤ 4 * W)
    have hJ_card : (J_out4.card : ℝ) ≤ C_out_rat * (c_vol * W ^ d) := by
      set z_s : S d := ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using hz⟩
      set F_out : Finset (S d) := J_out4.image x
      have hJ_inj : Set.InjOn x (J_out4 : Set (Fin N)) := fun i _ j _ hij => hcfg.hmin.1 hij
      have hcard_eq : J_out4.card = F_out.card := (Finset.card_image_of_injOn hJ_inj).symm
      rw [hcard_eq]
      have hrc_le2 : r_c / R ≤ 2 := by
        rw [div_le_iff₀ hR_pos, hrc_def]
        linarith [min_le_right c_sep (1 : ℝ), scaleR_ge_one (d := d) hcfg.hN]
      have hrc_le4W : r_c / R ≤ 4 * W / R :=
        div_le_div_of_nonneg_right (by rw [hrc_def]; linarith [min_le_right c_sep (1 : ℝ)]) hR_pos.le
      have hpk := hpk_bd z_s (r_c / R) (4 * W / R) F_out (div_pos hrc_pos hR_pos) hrc_le2 hrc_le4W
        (fun a ha => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
          have h4 := (Finset.mem_filter.mp hj).2.2
          rw [le_div_iff₀ hR_pos, ← abs_of_pos hR_pos, ← Real.norm_eq_abs, mul_comm, ← norm_smul, smul_sub]
          exact h4)
        (fun a ha b hb hab => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
          have hne : i ≠ j := fun h => hab (congr_arg x h)
          rw [div_le_iff₀ hR_pos, ← abs_of_pos hR_pos, ← Real.norm_eq_abs, mul_comm, ← norm_smul, smul_sub, hrc_def]
          exact (min_le_left c_sep 1).trans (sep_rescaled hcfg hne))
      refine hpk.trans_eq ?_
      have hdiv : (4 * W / R) / (r_c / R) = (4 / r_c) * W := by field_simp [hR_pos.ne', hrc_pos.ne']
      rw [hdiv, mul_pow, hCout_def]; field_simp [hc_vol.ne']
    let g_dom : S d → ℝ := fun w =>
      (∑ i : Fin n, shortRieszK s (R • (w : Amb d) - R • (pts i : Amb d))) +
      (∑ j ∈ J_out4, shortRieszK s (R • (w : Amb d) - R • (x j : Amb d))) +
      (C_sh_pot * C_Z + C_sh_pot * C_cmp + C_far) * b
    have hshort_i_all : ∀ a : S d,
        Integrable (fun w : S d => shortRieszK s (R • (w : Amb d) - R • (a : Amb d))) (sigma d) := fun a => by
      have h := (integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd MeasurableSet.univ MeasurableSet.univ
        (K := fun u v => shortRieszK s (u - v))
        ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
          ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
        zero_le_one (fun u v => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).2.1 a
      simpa only [Set.indicator_univ] using h
    have hshort_int_le : ∀ a : S d,
        ∫ w in S_D, shortRieszK s (R • (w : Amb d) - R • (a : Amb d)) ∂(sigma d) ≤ C_int / (N : ℝ) := fun a => by
      have h1 := setIntegral_le_integral (s := S_D) (hshort_i_all a)
        (Eventually.of_forall fun w => shortRieszK_nonneg s _)
      have hrev : (∫ w : S d, shortRieszK s (R • (w : Amb d) - R • (a : Amb d)) ∂(sigma d)) =
          ∫ w : S d, shortRieszK s (R • (a : Amb d) - R • (w : Amb d)) ∂(sigma d) :=
        integral_congr_ae (Eventually.of_forall fun w => by dsimp only; unfold shortRieszK; rw [norm_sub_rev])
      rw [le_div_iff₀ hN_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_left (h1.trans_eq hrev) hN_pos.le).trans (hint_bd hcfg.hN a)
    have hdom_pt : ∀ w ∈ S_D,
        ptsEvalOn d N n pts D (fun u => ‖R • (w : Amb d) - u‖ ^ (-s)) + P_ext0 (R • (w : Amb d)) ≤ g_dom w :=
      fun w hw => competitor_repair_add_dom hd hsd hp_lo hcfg hz hUz hW1 hWR hC_far hmem hEZ hEx_c hsh_pot_bd hfar_osc w hw
    have hf_int_SD : IntegrableOn (fun w : S d =>
        ptsEvalOn d N n pts D (fun u => ‖R • (w : Amb d) - u‖ ^ (-s)) + P_ext0 (R • (w : Amb d))) S_D (sigma d) := by
      have hi1 : IntegrableOn (fun w : S d => ∑ i : Fin n, ‖R • (w : Amb d) - R • (pts i : Amb d)‖ ^ (-s)) S_D (sigma d) := by
        refine (integrable_finsetSum _ fun i _ => ?_).integrableOn
        have hr := (integral_riesz_sigma hd hsd (pts i)).1.const_mul (R ^ (-s))
        refine hr.congr (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, Real.mul_rpow hR_pos.le (norm_nonneg _)]
      have hi2 : IntegrableOn (fun w : S d => (N : ℝ) * ∫ y : S d,
          D.indicator (fun u => ‖R • (w : Amb d) - u‖ ^ (-s)) (R • (y : Amb d)) ∂(sigma d)) S_D (sigma d) := by
        have hrp := (integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd MeasurableSet.univ hD_meas
          (K := fun u v => ‖u - v‖ ^ (-s))
          ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s))
          zero_le_one (fun u v => by rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul])).2.2
        exact ((hrp.integral_prod_left.const_mul (N : ℝ)).congr (Eventually.of_forall fun w => by
          dsimp only; simp only [Set.indicator_univ]; rfl)).integrableOn
      have hi3 : IntegrableOn (fun w : S d => P_ext0 (R • (w : Amb d))) S_D (sigma d) :=
        (integrable_indicator_iff hSD_m).mp ((hPnear_int.add hPfar_int).congr (Eventually.of_forall fun w => by
          dsimp only [Pi.add_apply, P_ext0, P_near, P_far0]
          by_cases hw : R • (w : Amb d) ∈ D
          · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, Set.indicator_of_mem (show w ∈ S_D from hw)]
          · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, add_zero, Set.indicator_of_notMem (show w ∉ S_D from hw)]))
      refine ((hi1.sub hi2).congr_fun (fun w _ => ?_) hSD_m).add hi3
      unfold ptsEvalOn; dsimp only
      exact congrArg (· - (N : ℝ) * ∫ y : S d, D.indicator (fun u => ‖R • (w : Amb d) - u‖ ^ (-s))
        (R • (y : Amb d)) ∂(sigma d))
        (Finset.sum_congr rfl fun i _ => (Set.indicator_of_mem (hmem i) (fun u => ‖R • (w : Amb d) - u‖ ^ (-s))).symm)
    have hgi1 : IntegrableOn (fun w : S d => ∑ i : Fin n, shortRieszK s (R • (w : Amb d) - R • (pts i : Amb d))) S_D (sigma d) :=
      (integrable_finsetSum _ fun i _ => hshort_i_all (pts i)).integrableOn
    have hgi2 : IntegrableOn (fun w : S d => ∑ j ∈ J_out4, shortRieszK s (R • (w : Amb d) - R • (x j : Amb d))) S_D (sigma d) :=
      (integrable_finsetSum _ fun j _ => hshort_i_all (x j)).integrableOn
    have hgi12 : IntegrableOn (fun w : S d =>
        (∑ i : Fin n, shortRieszK s (R • (w : Amb d) - R • (pts i : Amb d))) +
        (∑ j ∈ J_out4, shortRieszK s (R • (w : Amb d) - R • (x j : Amb d)))) S_D (sigma d) := hgi1.add hgi2
    have hg_int_SD : IntegrableOn g_dom S_D (sigma d) :=
      hgi12.add (integrableOn_const (measure_ne_top (sigma d) _))
    have hmono := setIntegral_mono_on hf_int_SD hg_int_SD hSD_m hdom_pt
    have hg_eq : ∫ w in S_D, g_dom w ∂(sigma d) =
        (∑ i : Fin n, ∫ w in S_D, shortRieszK s (R • (w : Amb d) - R • (pts i : Amb d)) ∂(sigma d)) +
        (∑ j ∈ J_out4, ∫ w in S_D, shortRieszK s (R • (w : Amb d) - R • (x j : Amb d)) ∂(sigma d)) +
        ((C_sh_pot * C_Z + C_sh_pot * C_cmp + C_far) * b) * (sigma d).real S_D := by
      dsimp only [g_dom]
      rw [integral_add hgi12 (integrableOn_const (measure_ne_top (sigma d) _)),
        integral_add hgi1 hgi2,
        integral_finsetSum _ (fun i _ => (hshort_i_all (pts i)).integrableOn),
        integral_finsetSum _ (fun j _ => (hshort_i_all (x j)).integrableOn),
        setIntegral_const, smul_eq_mul, mul_comm]
    have hsum_pts : (∑ i : Fin n, ∫ w in S_D, shortRieszK s (R • (w : Amb d) - R • (pts i : Amb d)) ∂(sigma d)) ≤
        C_m_rat * C_int * (sigma d).real S_D := by
      have h1 : (∑ i : Fin n, ∫ w in S_D, shortRieszK s (R • (w : Amb d) - R • (pts i : Amb d)) ∂(sigma d)) ≤
          (n : ℝ) * (C_int / (N : ℝ)) := by
        refine (Finset.sum_le_sum fun i _ => hshort_int_le (pts i)).trans_eq ?_
        simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : (n : ℝ) / (N : ℝ) ≤ C_m_rat * (sigma d).real S_D := by
        rw [div_le_iff₀ hN_pos]
        calc (n : ℝ) ≤ C_m_rat * (c_vol * W ^ d) := hn_le_m
          _ = C_m_rat * ((N : ℝ) * (sigma d).real S_D) := by rw [← hNvol]
          _ = C_m_rat * (sigma d).real S_D * (N : ℝ) := by ring
      calc (∑ i : Fin n, ∫ w in S_D, shortRieszK s (R • (w : Amb d) - R • (pts i : Amb d)) ∂(sigma d))
          ≤ ((n : ℝ) / (N : ℝ)) * C_int := h1.trans_eq (by ring)
        _ ≤ (C_m_rat * (sigma d).real S_D) * C_int := mul_le_mul_of_nonneg_right h2 hC_int.le
        _ = C_m_rat * C_int * (sigma d).real S_D := by ring
    have hsum_out : (∑ j ∈ J_out4, ∫ w in S_D, shortRieszK s (R • (w : Amb d) - R • (x j : Amb d)) ∂(sigma d)) ≤
        C_out_rat * C_int * (sigma d).real S_D := by
      have h1 : (∑ j ∈ J_out4, ∫ w in S_D, shortRieszK s (R • (w : Amb d) - R • (x j : Amb d)) ∂(sigma d)) ≤
          (J_out4.card : ℝ) * (C_int / (N : ℝ)) := by
        refine (Finset.sum_le_sum fun j _ => hshort_int_le (x j)).trans_eq ?_
        simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : (J_out4.card : ℝ) / (N : ℝ) ≤ C_out_rat * (sigma d).real S_D := by
        rw [div_le_iff₀ hN_pos]
        calc (J_out4.card : ℝ) ≤ C_out_rat * (c_vol * W ^ d) := hJ_card
          _ = C_out_rat * ((N : ℝ) * (sigma d).real S_D) := by rw [← hNvol]
          _ = C_out_rat * (sigma d).real S_D * (N : ℝ) := by ring
      calc (∑ j ∈ J_out4, ∫ w in S_D, shortRieszK s (R • (w : Amb d) - R • (x j : Amb d)) ∂(sigma d))
          ≤ ((J_out4.card : ℝ) / (N : ℝ)) * C_int := h1.trans_eq (by ring)
        _ ≤ (C_out_rat * (sigma d).real S_D) * C_int := mul_le_mul_of_nonneg_right h2 hC_int.le
        _ = C_out_rat * C_int * (sigma d).real S_D := by ring
    have hCm_nn : 0 ≤ C_m_rat := by rw [hCm_def]; positivity
    have hCout_nn : 0 ≤ C_out_rat := by
      have : 0 ≤ C_out_rat * (c_vol * W ^ d) := le_trans (Nat.cast_nonneg _) hJ_card
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have hcomb : C_m_rat * C_int + C_out_rat * C_int + (C_sh_pot * C_Z + C_sh_pot * C_cmp + C_far) * b ≤
        (C_Z + 1) * (C_add_rb / 2) * b := by
      rw [hCadd_rb_def]
      have h1 : (C_m_rat * C_int + C_out_rat * C_int) * 1 ≤ (C_m_rat * C_int + C_out_rat * C_int) * b :=
        mul_le_mul_of_nonneg_left hb_ge1 (by positivity)
      have h2 : C_sh_pot * C_Z * b ≤ C_sh_pot * (C_Z + 1) * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC_sh_pot.le) (by linarith)
      have h3 : (C_m_rat * C_int + C_out_rat * C_int + C_sh_pot * C_cmp + C_far) * b ≤
          (C_Z + 1) * ((C_m_rat * C_int + C_out_rat * C_int + C_sh_pot * C_cmp + C_far) * b) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    calc ∫ w in S_D, (ptsEvalOn d N n pts D (fun u => ‖R • (w : Amb d) - u‖ ^ (-s)) +
            P_ext0 (R • (w : Amb d))) ∂(sigma d)
        ≤ ∫ w in S_D, g_dom w ∂(sigma d) := hmono
      _ ≤ (C_m_rat * C_int + C_out_rat * C_int + (C_sh_pot * C_Z + C_sh_pot * C_cmp + C_far) * b) *
            (sigma d).real S_D := by rw [hg_eq]; linarith
      _ ≤ ((C_Z + 1) * (C_add_rb / 2) * b) * (sigma d).real S_D :=
          mul_le_mul_of_nonneg_right hcomb hSD_pos.le
  have hPext0_int : Integrable (fun w : S d => D.indicator P_ext0 (R • (w : Amb d))) (sigma d) :=
    (hPnear_int.add hPfar_int).congr (Eventually.of_forall fun w => by
      dsimp only [Pi.add_apply, P_ext0, P_near, P_far0]
      by_cases hw : R • (w : Amb d) ∈ D
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, add_zero])
  obtain ⟨Y, hY_inj, _, hY_mem, hY_le⟩ :=
    repair_add_bound hd hcfg.hN hs_pos hsd hD_meas hSD_pos hinj hmem
      hPext0_int havg_bd hstep_bd k
  let e_fin : Fin m ≃ Fin (n + k) := finCongr hnk.symm
  let pts' : Fin m → S d := fun i => Y (e_fin i)
  refine ⟨pts', fun i₁ i₂ heq => e_fin.injective (hY_inj heq), fun i => hY_mem (e_fin i), ?_⟩
  have hE_eq : localEnergy d N m pts' D s + 2 * ptsEvalOn d N m pts' D P_ext0 =
      localEnergy d N (n + k) Y D s + 2 * ptsEvalOn d N (n + k) Y D P_ext0 :=
    (localEnergy_finCongr (N := N) hnk Y D s P_ext0).symm
  rw [hE_eq]
  refine hY_le.trans ?_
  rw [hr_eq]
  have h1 : 2 * (k : ℝ) * ((C_Z + 1) * (C_add_rb / 2) * b) ≤
      (C_Z + 1) * (max C_del_rb C_add_rb * ((k : ℝ) * b)) := by
    have hle : C_add_rb ≤ max C_del_rb C_add_rb := le_max_right _ _
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (show 0 ≤ (k : ℝ) * b by positivity))
      (by linarith : 0 ≤ C_Z + 1)
    linarith
  have h2 : (k : ℝ) * ((k : ℝ) - 1) * (C_add_r2 * W ^ (α - (d : ℝ))) ≤
      (C_Z + 1) * (max C_del_r2 C_add_r2 * ((k : ℝ) ^ 2 * W ^ (α - (d : ℝ)))) := by
    have hk2 : (k : ℝ) * ((k : ℝ) - 1) ≤ (k : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
    have hle : C_add_r2 ≤ max C_del_r2 C_add_r2 := le_max_right _ _
    have hCadd_r2_nn : 0 ≤ C_add_r2 := by rw [hCadd_r2_def]; positivity
    have h3 : (k : ℝ) * ((k : ℝ) - 1) * (C_add_r2 * W ^ (α - (d : ℝ))) ≤
        max C_del_r2 C_add_r2 * ((k : ℝ) ^ 2 * W ^ (α - (d : ℝ))) := by
      calc (k : ℝ) * ((k : ℝ) - 1) * (C_add_r2 * W ^ (α - (d : ℝ)))
          ≤ (k : ℝ) ^ 2 * (C_add_r2 * W ^ (α - (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hk2 (by positivity)
        _ = C_add_r2 * ((k : ℝ) ^ 2 * W ^ (α - (d : ℝ))) := by ring
        _ ≤ max C_del_r2 C_add_r2 * ((k : ℝ) ^ 2 * W ^ (α - (d : ℝ))) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
    exact h3.trans (le_mul_of_one_le_left (by
      have : 0 ≤ max C_del_r2 C_add_r2 := le_trans hCadd_r2_nn hle; positivity) (by linarith))
  linarith

/-- Master `(S5)` competitor energy comparison on an equal-area ball `D = eaBall d z U R W`. -/
theorem competitor_energy_comparison {d : ℕ} (hd : 2 ≤ d) {s p : ℝ}
    (hs_gt : (d : ℝ) - 1 < s) (hsd : s < (d : ℝ))
    (hp_lo : (d : ℝ) - s ≤ p) (hp_hi : p < 1)
    (m_ord : ℕ) (hm_ord : 1 ≤ m_ord)
    {c_sep C_cov C_sc : ℝ} (hc_sep : 0 < c_sep) (hC_sc : 0 < C_sc) :
    ∃ C_cmp_e : ℝ, 0 < C_cmp_e ∧
      ∀ {N n : ℕ} {x : Fin N → S d}
        (_ : SmoothCountConfig d N s p m_ord c_sep C_cov C_sc x)
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        {pts : Fin n → S d} {C_Z : ℝ},
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let D : Set (Amb d) := eaBall d z U R W
        let α : ℝ := (d : ℝ) - s
        let a_exp : ℝ := 2 * p - α
        let b : ℝ := logFactor p α W
        let m : ℕ := (Finset.univ.filter (fun i : Fin N => R • (x i : Amb d) ∈ D)).card
        let r : ℝ := |(n : ℝ) - (m : ℝ)|
        Function.Injective pts →
        (∀ i : Fin n, R • (pts i : Amb d) ∈ D) →
        (∀ i j : Fin n, i ≠ j → c_sep ≤ ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖) →
        (∀ i : Fin n, ∀ j : Fin N, R • (x j : Amb d) ∉ D → ‖R • (x j : Amb d) - R • z‖ ≤ 4 * W →
          c_sep ≤ ‖R • (pts i : Amb d) - R • (x j : Amb d)‖) →
        HasClippedCount d N n pts p m_ord C_Z D →
        localEnergy d N N x D s ≤
          localEnergy d N n pts D s +
            C_cmp_e * (C_Z + 1) * (energyErr d a_exp W + r * b + r ^ 2 * W ^ (α - (d : ℝ))) := by
  have hs_pos : 0 < s := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hα_pos : 0 < (d : ℝ) - s := by linarith
  have hp_pos : 0 < p := by linarith
  set α : ℝ := (d : ℝ) - s
  set a_exp : ℝ := 2 * p - α
  -- Gather all component bounds
  obtain ⟨C_ball, hC_ball, hball_cc⟩ := clipped_count_eaBall hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_cmp, hC_cmp, hcmp_cc⟩ := clipped_count_eaBall_compl hd (s := s) hp_hi m_ord hc_sep (C_cov := C_cov) hC_sc
  obtain ⟨C_cross, hC_cross, hcross_bd⟩ := ptsDoubleOn_riesz_near_cross_bound hd hs_gt hsd hp_lo hc_sep m_ord 0
  obtain ⟨C_far, hC_far, hfar_bd⟩ := far_tail_potential_bounds hd hs_gt hsd hp_lo m_ord hm_ord (c_sep := c_sep) (C_cov := C_cov) hC_sc
  obtain ⟨C_pot, hC_pot, hpot_bd⟩ := ptsEvalOn_riesz_near_bound hd hs_gt hsd hp_lo hc_sep m_ord
  obtain ⟨C_sh_pot, hC_sh_pot, hsh_pot_bd⟩ := ptsEvalOn_riesz_shells_bound hd hs_gt hsd hp_lo m_ord
  obtain ⟨C_int, hC_int, hint_bd⟩ := shortRieszK_integral_bound hd hs_pos hsd
  obtain ⟨C_sum, hC_sum, hsum_bd⟩ := shortRieszK_sum_bound hd hs_pos hc_sep
  obtain ⟨C_pk, hC_pk, hpk_bd⟩ := packing_card_le_ball hd
  obtain ⟨C_rad, hC_rad, hrad_bd⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m_ord
  have hC_rad_pos : 0 < C_rad := by linarith
  set vol1 : ℝ := volume.real (Metric.closedBall (0 : Ed d) 1)
  have hvol1 : 0 < vol1 := volume_real_unit_closedBall_ed_pos d
  set c_vol : ℝ := (sphereArea d)⁻¹ * vol1
  have hc_vol : 0 < c_vol := mul_pos (inv_pos.mpr (sphereArea_pos d)) hvol1
  set C_cap : ℝ := ((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹ * (4 : ℝ) ^ ((d : ℝ) - s)
  have hC_cap : 0 < C_cap := mul_pos (mul_pos (inv_pos.mpr hα_pos) (inv_pos.mpr (capArea_two_pos hd))) (by positivity)
  -- Threshold `W₀` above which `m ≥ (c_vol / 2) * W ^ d` and `m ≥ 2`
  set C_cnt : ℝ := C_ball * (C_rad * (2 ^ m_ord : ℝ)) * (4 : ℝ) ^ ((d : ℝ) - p)
  set W₀ : ℝ := max 1 (max ((4 * C_cnt / c_vol) ^ (1 / p)) ((4 / c_vol) ^ (1 / (d : ℝ))))
  have hW₀_ge1 : 1 ≤ W₀ := le_max_left _ _
  -- Combined constants
  set C_ext_eval : ℝ := 2 * (C_cross * (C_ball * C_cmp + 1) + C_far * C_ball +
    C_cross * (C_cmp + 1) + C_far)
  set C_del_rb : ℝ := 2 * (C_pot + (C_sum + C_int + C_sh_pot * C_cmp) + C_far)
  set C_del_r2 : ℝ := max (4 / c_vol) (2 * W₀ ^ d) * C_cap
  set r_c : ℝ := min c_sep 1
  have hrc_pos : 0 < r_c := lt_min hc_sep one_pos
  set C_m_rat : ℝ := 1 + C_cnt / c_vol
  set C_out_rat : ℝ := C_pk * (4 / r_c) ^ d / c_vol
  set C_add_rb : ℝ := 2 * (C_m_rat * C_int + C_sh_pot + C_out_rat * C_int + C_sh_pot * C_cmp + C_far)
  set C_add_r2 : ℝ := C_cap / c_vol
  set C_cmp_e : ℝ := max C_ext_eval (max (max C_del_rb C_add_rb) (max C_del_r2 C_add_r2)) + 1
  refine ⟨C_cmp_e, by positivity, fun {N n} {x} hcfg {z} hz {U} hUz {W} hW1 hWR {pts C_Z} => ?_⟩
  intro R D α' a_exp' b m r hinj hmem hsep_Z hsep_Zx hEZ
  have hR_pos : 0 < R := scaleR_pos hcfg.hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hc'_le8 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := c_ea'_le_one_eighth hd
  have hW_lt_cea : W < Part4aEqualAreaAndDiv.c_ea d * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have h64W : 64 * W ≤ 3 * R := by nlinarith [Part4aEqualAreaAndDiv.c_ea'_pos d hd]
  have hCZ : 0 ≤ C_Z := hEZ.2.1
  have hD_meas : MeasurableSet D := hEZ.1
  have hD_2W : ∀ y ∈ D, ‖y - R • z‖ ≤ 2 * W := fun y hy => by
    change y ∈ eaBall d z U R W at hy; rw [eaBall_eq_ellipsoidCut_zero] at hy
    exact ellipsoidCut_subset_ball hd hz hUz hR_pos hW_pos.le hW_lt_cea.le 0 Fin.elim0 hy
  have hb_ge1 : 1 ≤ b := by
    dsimp only [b]; unfold logFactor; split_ifs
    · linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * W by linarith)]
    · exact le_rfl
  have hE_nn : 0 ≤ energyErr d a_exp W := by
    unfold energyErr; have := dyadicJ_ge_one a_exp W; positivity
  have hEx : HasClippedCount d N N x p m_ord C_ball D := hball_cc hcfg hz hUz hW1 hWR
  have hEx_c : HasClippedCount d N N x p m_ord C_cmp Dᶜ := hcmp_cc hcfg hz hUz hW1 hWR
  have hNvol : (N : ℝ) * (sigma d).real {w : S d | R • (w : Amb d) ∈ D} = c_vol * W ^ d :=
    eaBall_N_sigma_real hd hcfg.hN hz hUz hW_pos.le hW_lt_cea
  -- Discrepancy bound `|m - c_vol * W ^ d| ≤ C_cnt * W ^ (d - p)` via smooth cutoff `χ_D = 1` on `D`
  have hm_disc : |(m : ℝ) - c_vol * W ^ d| ≤ C_cnt * W ^ ((d : ℝ) - p) := by
    let χ_D : Amb d → ℝ := fun a => stressChi (‖a - R • z‖ / (2 * W))
    have hχ_cd : ContDiff ℝ (m_ord : ℕ) χ_D := (radial_cutoff_contDiff (R • z) (2 * W)).of_le (by simp)
    have hχ_1 : ∀ y : S d, R • (y : Amb d) ∈ D → χ_D (R • (y : Amb d)) = 1 := fun y hy =>
      stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr (hD_2W _ hy))
    have hev_eq : ptsEvalOn d N N x D χ_D = (m : ℝ) - c_vol * W ^ d := by
      rw [← hNvol]; unfold ptsEvalOn; dsimp only
      congr 1
      · dsimp only [m]; rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : R • (x i : Amb d) ∈ D
        · rw [Set.indicator_of_mem hi, hχ_1 _ hi]; simp [hi]
        · rw [Set.indicator_of_notMem hi]; simp [hi]
      · congr 1
        have hS_m : MeasurableSet {w : S d | R • (w : Amb d) ∈ D} :=
          (continuous_subtype_val.const_smul R).measurable hD_meas
        have hind : (fun w : S d => D.indicator χ_D (R • (w : Amb d))) =
            {w : S d | R • (w : Amb d) ∈ D}.indicator (fun _ => (1 : ℝ)) := by
          ext w; by_cases hw : R • (w : Amb d) ∈ D
          · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show w ∈ {w : S d | R • (w : Amb d) ∈ D} from hw),
              hχ_1 _ hw]
          · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show w ∉ {w : S d | R • (w : Amb d) ∈ D} from hw)]
        rw [hind, integral_indicator_const (1 : ℝ) hS_m, smul_eq_mul, mul_one]
    rw [← hev_eq]
    have hRz_norm : ‖R • z‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hz, mul_one]
    have hχ_bd : ∀ j ≤ m_ord, ∀ a : Amb d,
        ‖iteratedFDeriv ℝ j χ_D a‖ ≤ (C_rad * (2 ^ m_ord : ℝ)) * (4 * W) ^ (-(j : ℝ)) := by
      intro j hj a
      have h1 := hrad_bd (R • z) (2 * W) (by positivity) j hj a
      have h2 : (2 * W) ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * (4 * W) ^ (-(j : ℝ)) := by
        calc (2 * W) ^ (-(j : ℝ))
            = (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (-(j : ℝ)) * (2 * W) ^ (-(j : ℝ))) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
          _ = (2 : ℝ) ^ (j : ℝ) * (4 * W) ^ (-(j : ℝ)) := by
              rw [← Real.mul_rpow (by norm_num) (by positivity), show (2 : ℝ) * (2 * W) = 4 * W by ring]
      have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 ^ m_ord : ℝ) := by
        rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
      rw [h2] at h1
      exact h1.trans (by
        calc C_rad * ((2 : ℝ) ^ (j : ℝ) * (4 * W) ^ (-(j : ℝ)))
            = (C_rad * (2 : ℝ) ^ (j : ℝ)) * (4 * W) ^ (-(j : ℝ)) := by ring
          _ ≤ (C_rad * (2 ^ m_ord : ℝ)) * (4 * W) ^ (-(j : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2j hC_rad_pos.le) (by positivity))
    have hc := hEx.2.2 (R • z) (4 * W) (C_rad * (2 ^ m_ord : ℝ)) χ_D hRz_norm (by linarith) (by linarith)
      (by positivity) hχ_cd
      (fun a ha => by
        have h2 : 2 ≤ ‖a - R • z‖ / (2 * W) := by rw [le_div_iff₀ (by positivity)]; linarith
        exact stressChi_zero_of_two_le h2) hχ_bd
    refine hc.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hW_pos.le]; dsimp only [C_cnt]; ring
  -- Define `P_near` and `P_ext0`
  let K_near : Amb d → Amb d → ℝ := fun a b =>
    stressChi (‖a - b‖ / (2 : ℝ) ^ (dyadicN W)) * ‖a - b‖ ^ (-s)
  let P_near : Amb d → ℝ := fun a => ptsEvalOn d N N x Dᶜ (K_near a)
  let P_far0 : Amb d → ℝ := fun a => farTailPot N x s W a - farTailPot N x s W (R • z)
  let P_ext0 : Amb d → ℝ := fun a => P_near a + P_far0 a
  -- Integrability of `K_near` on `D × Dᶜ`, `P_near` and `P_far0` on `D`
  have hKnear_int : Integrable (fun q : S d × S d =>
      D.indicator (fun a => Dᶜ.indicator (K_near a) (R • (q.2 : Amb d))) (R • (q.1 : Amb d)))
      ((sigma d).prod (sigma d)) ∧
      (∀ j : Fin N, Integrable (fun y : S d =>
        D.indicator (fun a => K_near a (R • (x j : Amb d))) (R • (y : Amb d))) (sigma d)) := by
    have hkn := integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd hD_meas hD_meas.compl (K := K_near)
      (((stressChi_contDiff.continuous.comp ((continuous_norm.comp (continuous_fst.sub continuous_snd)).div_const _)).measurable).mul
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
      zero_le_one (fun a b => by
        dsimp only [K_near]
        rw [abs_of_nonneg (mul_nonneg (stressChi_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)), one_mul]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (stressChi_le_one _))
    exact ⟨hkn.2.2, fun j => hkn.2.1 (x j)⟩
  have hPnear_int : Integrable (fun w : S d => D.indicator P_near (R • (w : Amb d))) (sigma d) := by
    have heq : (fun w : S d => D.indicator P_near (R • (w : Amb d))) =
        fun w : S d => (∑ j : Fin N, Dᶜ.indicator (fun b => D.indicator (fun a => K_near a b) (R • (w : Amb d)))
          (R • (x j : Amb d))) -
        (N : ℝ) * ∫ y : S d, D.indicator (fun a => Dᶜ.indicator (K_near a) (R • (y : Amb d)))
          (R • (w : Amb d)) ∂(sigma d) := by
      ext w; by_cases hw : R • (w : Amb d) ∈ D
      · rw [Set.indicator_of_mem hw]; dsimp only [P_near, ptsEvalOn]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : R • (x j : Amb d) ∈ Dᶜ
          · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, Set.indicator_of_mem hw]
          · rw [Set.indicator_of_notMem hj, Set.indicator_of_notMem hj]
        · exact congrArg ((N : ℝ) * ·) (integral_congr_ae (Eventually.of_forall fun y => by
            dsimp only
            by_cases hy : R • (y : Amb d) ∈ Dᶜ
            · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hy]
            · rw [Set.indicator_of_mem hw, Set.indicator_of_notMem hy]))
      · rw [Set.indicator_of_notMem hw]
        have h1 : (∑ j : Fin N, Dᶜ.indicator (fun b => D.indicator (fun a => K_near a b) (R • (w : Amb d)))
            (R • (x j : Amb d))) = 0 := Finset.sum_eq_zero fun j _ => by
          by_cases hj : R • (x j : Amb d) ∈ Dᶜ
          · rw [Set.indicator_of_mem hj, Set.indicator_of_notMem hw]
          · rw [Set.indicator_of_notMem hj]
        have h2 : (∫ y : S d, D.indicator (fun a => Dᶜ.indicator (K_near a) (R • (y : Amb d)))
            (R • (w : Amb d)) ∂(sigma d)) = 0 := by
          simp [Set.indicator_of_notMem hw]
        rw [h1, h2, mul_zero, sub_zero]
    rw [heq]
    refine (integrable_finsetSum _ fun j _ => ?_).sub (hKnear_int.1.integral_prod_left.const_mul (N : ℝ))
    by_cases hj : R • (x j : Amb d) ∈ Dᶜ
    · simp only [Set.indicator_of_mem hj]; exact hKnear_int.2 j
    · simp only [Set.indicator_of_notMem hj]; exact integrable_zero _ _ _
  have hPfar_int : Integrable (fun w : S d => D.indicator P_far0 (R • (w : Amb d))) (sigma d) := by
    have hfar_cont : Continuous (fun w : S d => farTailPot N x s W (R • (w : Amb d))) :=
      farTailPot_continuous hd hcfg.hN hW1 hWR x
    have hm_f : Measurable (fun w : S d => R • (w : Amb d)) := (continuous_subtype_val.const_smul R).measurable
    exact (((hfar_cont.sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator (hm_f hD_meas)).congr (Eventually.of_forall fun w => by
        dsimp only
        by_cases hw : R • (w : Amb d) ∈ D
        · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show w ∈ (fun w : S d => R • (w : Amb d)) ⁻¹' D from hw)]; rfl
        · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show w ∉ (fun w : S d => R • (w : Amb d)) ⁻¹' D from hw)])
  -- Bound `|ptsEvalOn x D P_ext0|` and `|ptsEvalOn pts D P_ext0|` by `O((C_Z + 1) * energyErr)`
  have hPext_x : |ptsEvalOn d N N x D P_ext0| ≤ (C_cross * (C_ball * C_cmp + 1) + C_far * C_ball) * energyErr d a_exp W := by
    rw [ptsEvalOn_add hPnear_int hPfar_int]
    have h1 : ptsEvalOn d N N x D P_near = ptsDoubleOn d N N N x x D Dᶜ K_near :=
      (ptsDoubleOn_eq_iterated_ptsEvalOn_disjoint disjoint_compl_right hKnear_int.1 hKnear_int.2).symm
    have hbd1 : |ptsEvalOn d N N x D P_near| ≤ C_cross * (C_ball * C_cmp + 1) * energyErr d a_exp W := by
      rw [h1]
      have hD_eq : D = ellipsoidCut d z U R W 0 Fin.elim0 := eaBall_eq_ellipsoidCut_zero d z U R W
      exact hcross_bd hcfg.hN hz hUz hW1 hWR Fin.elim0 (fun k => k.elim0) (fun k => k.elim0)
        hD_eq.le (by rw [← hD_eq])
        (fun i j hij _ _ => sep_rescaled hcfg hij)
        (fun i j hij _ _ _ _ => sep_rescaled hcfg hij)
        (fun i j hij _ _ _ => sep_rescaled hcfg (fun h => hij (congr_arg x h)))
        hEx hEx_c
    have hbd2 := (hfar_bd hcfg hz hW1 hWR).2 hD_2W hEx
    calc |ptsEvalOn d N N x D P_near + ptsEvalOn d N N x D P_far0|
        ≤ |ptsEvalOn d N N x D P_near| + |ptsEvalOn d N N x D P_far0| := abs_add_le _ _
      _ ≤ C_cross * (C_ball * C_cmp + 1) * energyErr d a_exp W + C_far * C_ball * energyErr d a_exp W := by linarith
      _ = (C_cross * (C_ball * C_cmp + 1) + C_far * C_ball) * energyErr d a_exp W := by ring
  have hPext_Z : |ptsEvalOn d N n pts D P_ext0| ≤ (C_cross * (C_Z * C_cmp + 1) + C_far * C_Z) * energyErr d a_exp W := by
    rw [ptsEvalOn_add hPnear_int hPfar_int]
    have h1 : ptsEvalOn d N n pts D P_near = ptsDoubleOn d N n N pts x D Dᶜ K_near :=
      (ptsDoubleOn_eq_iterated_ptsEvalOn_disjoint disjoint_compl_right hKnear_int.1 hKnear_int.2).symm
    have hbd1 : |ptsEvalOn d N n pts D P_near| ≤ C_cross * (C_Z * C_cmp + 1) * energyErr d a_exp W := by
      rw [h1]
      have hD_eq : D = ellipsoidCut d z U R W 0 Fin.elim0 := eaBall_eq_ellipsoidCut_zero d z U R W
      exact hcross_bd hcfg.hN hz hUz hW1 hWR Fin.elim0 (fun k => k.elim0) (fun k => k.elim0)
        hD_eq.le (by rw [← hD_eq])
        (fun i j hij _ _ => hsep_Z i j hij)
        (fun i j hij _ _ _ _ => sep_rescaled hcfg hij)
        (fun i j _ _ hjDc hj4 => hsep_Zx i j hjDc hj4)
        hEZ hEx_c
    have hbd2 := (hfar_bd hcfg hz hW1 hWR).2 hD_2W hEZ
    calc |ptsEvalOn d N n pts D P_near + ptsEvalOn d N n pts D P_far0|
        ≤ |ptsEvalOn d N n pts D P_near| + |ptsEvalOn d N n pts D P_far0| := abs_add_le _ _
      _ ≤ C_cross * (C_Z * C_cmp + 1) * energyErr d a_exp W + C_far * C_Z * energyErr d a_exp W := by linarith
      _ = (C_cross * (C_Z * C_cmp + 1) + C_far * C_Z) * energyErr d a_exp W := by ring
  -- Now construct the repaired `m`-point configuration `pts'` inside `D` with bounded increment
  have hrep : ∃ pts' : Fin m → S d, Function.Injective pts' ∧ (∀ k : Fin m, R • (pts' k : Amb d) ∈ D) ∧
      localEnergy d N m pts' D s + 2 * ptsEvalOn d N m pts' D P_ext0 ≤
        localEnergy d N n pts D s + 2 * ptsEvalOn d N n pts D P_ext0 +
          (C_Z + 1) * (max C_del_rb C_add_rb * (r * b) + max C_del_r2 C_add_r2 * (r ^ 2 * W ^ (α - (d : ℝ)))) := by
    rcases lt_trichotomy m n with hmn | hmn | hnm
    · -- Case 1: Deletion repair (`m < n`)
      have hr_eq : r = (n : ℝ) - (m : ℝ) := by
        dsimp only [r]
        have hmn' : (m : ℝ) < (n : ℝ) := by exact_mod_cast hmn
        rw [abs_of_pos (by linarith)]
      have hpot_i : ∀ i : Fin n, |ptsEvalOn d N n pts D (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s))| ≤
          C_pot * (C_Z + 1) * b := by
        intro i
        have hcongr : ptsEvalOn d N n pts D (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s)) =
            ptsEvalOn d N n pts D (fun b => stressChi (‖R • (pts i : Amb d) - b‖ / (2 : ℝ) ^ (dyadicN W)) *
              ‖R • (pts i : Amb d) - b‖ ^ (-s)) := by
          refine ptsEvalOn_congr fun w hw => ?_
          have hdist : ‖R • (pts i : Amb d) - R • (w : Amb d)‖ ≤ (2 : ℝ) ^ (dyadicN W) := by
            have htri := norm_sub_le (R • (pts i : Amb d) - R • z) (R • (w : Amb d) - R • z)
            have hsub : R • (pts i : Amb d) - R • z - (R • (w : Amb d) - R • z) =
                R • (pts i : Amb d) - R • (w : Amb d) := by abel
            rw [hsub] at htri; linarith [hD_2W _ (hmem i), hD_2W _ hw, dyadicN_ge hW1]
          rw [stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hdist), one_mul]
        rw [hcongr]
        exact hpot_bd hcfg.hN hEZ hW1 h64W (pts i) (fun j₁ j₂ hne _ _ => hsep_Z j₁ j₂ hne)
          (fun j hne _ => hsep_Z i j (fun h => hne (congr_arg pts h.symm)))
      have hext_i : ∀ i : Fin n, |P_ext0 (R • (pts i : Amb d))| ≤
          ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) * b := by
        intro i
        have h1 : |P_near (R • (pts i : Amb d))| ≤ (C_sum + C_int + C_sh_pot * C_cmp) * b := by
          have hsh := hsh_pot_bd hcfg.hN hEx_c hW1 h64W (pts i)
          have hpt_eq : K_near (R • (pts i : Amb d)) = fun w =>
              shortRieszK s (R • (pts i : Amb d) - w) +
                ∑ k ∈ Finset.range (dyadicN W), rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (pts i : Amb d) - w) := by
            ext w; dsimp only [K_near]; unfold shortRieszK rieszShellK
            rw [← Finset.sum_mul, ← add_mul, shellBump_telescoping ‖R • (pts i : Amb d) - w‖ (dyadicN W)]
          have hsh_i : Integrable (fun w : S d => Dᶜ.indicator (fun w' => shortRieszK s (R • (pts i : Amb d) - w'))
              (R • (w : Amb d))) (sigma d) :=
            (integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd MeasurableSet.univ hD_meas.compl
              (K := fun a b => shortRieszK s (a - b))
              ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
                ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
              zero_le_one (fun a b => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).1 (pts i)
          have hsum_i : Integrable (fun w : S d => Dᶜ.indicator (fun w' =>
              ∑ k ∈ Finset.range (dyadicN W), rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (pts i : Amb d) - w'))
              (R • (w : Amb d))) (sigma d) :=
            integrable_ite_sigma (N := N) hD_meas.compl (continuous_finsetSum _ fun k _ =>
              (rieszShellK_contDiff (by positivity)).continuous.comp (continuous_const.sub continuous_id))
          have hshort_pt : |ptsEvalOn d N N x Dᶜ (fun w' => shortRieszK s (R • (pts i : Amb d) - w'))| ≤
              C_sum + C_int := by
            unfold ptsEvalOn; dsimp only
            have hsum_le : |∑ j : Fin N, Dᶜ.indicator (fun w' => shortRieszK s (R • (pts i : Amb d) - w'))
                (R • (x j : Amb d))| ≤ C_sum := by
              rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _)]
              refine (Finset.sum_le_sum fun j _ => ?_).trans
                (hsum_bd hcfg.hN (fun j₁ j₂ hne => sep_rescaled hcfg hne) (pts i))
              by_cases hj : R • (x j : Amb d) ∈ Dᶜ
              · rw [Set.indicator_of_mem hj]
                by_cases h2 : ‖R • (pts i : Amb d) - R • (x j : Amb d)‖ ≤ 2
                · have hne : x j ≠ pts i := fun h => hj (h.symm ▸ hmem i)
                  have h4W : ‖R • (x j : Amb d) - R • z‖ ≤ 4 * W := by
                    have htri := norm_add_le (R • (x j : Amb d) - R • (pts i : Amb d)) (R • (pts i : Amb d) - R • z)
                    rw [sub_add_sub_cancel, norm_sub_rev (R • (x j : Amb d)) (R • (pts i : Amb d))] at htri
                    linarith [hD_2W _ (hmem i), hW1]
                  have hcs : c_sep ≤ ‖R • (pts i : Amb d) - R • (x j : Amb d)‖ := hsep_Zx i j hj h4W
                  split_ifs with h
                  · exact le_rfl
                  · exact absurd ⟨hne, hcs⟩ h
                · push Not at h2
                  rw [shortRieszK_zero_of_two_le s h2.le]
                  split_ifs <;> exact le_rfl
              · rw [Set.indicator_of_notMem hj]
                split_ifs
                · exact shortRieszK_nonneg s _
                · exact le_rfl
            have hint_le : |(N : ℝ) * ∫ w : S d, Dᶜ.indicator (fun w' => shortRieszK s (R • (pts i : Amb d) - w'))
                (R • (w : Amb d)) ∂(sigma d)| ≤ C_int := by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N),
                abs_of_nonneg (integral_nonneg fun w => Set.indicator_nonneg (fun _ _ => shortRieszK_nonneg s _) _)]
              have hall_i : Integrable (fun w : S d => shortRieszK s (R • (pts i : Amb d) - R • (w : Amb d))) (sigma d) := by
                have h := (integrable_riesz_prod_sigma (N := N) hd hcfg.hN hsd MeasurableSet.univ MeasurableSet.univ
                  (K := fun a b => shortRieszK s (a - b))
                  ((stressChi_contDiff.continuous.comp (continuous_norm.comp (continuous_fst.sub continuous_snd))).measurable.mul
                    ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-s)))
                  zero_le_one (fun a b => by rw [abs_of_nonneg (shortRieszK_nonneg s _), one_mul]; exact shortRieszK_le s _)).1 (pts i)
                simpa only [Set.indicator_univ] using h
              have hle := integral_mono hsh_i hall_i fun w => by
                dsimp only; by_cases hw : R • (w : Amb d) ∈ Dᶜ
                · rw [Set.indicator_of_mem hw]
                · rw [Set.indicator_of_notMem hw]; exact shortRieszK_nonneg s _
              exact (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg N)).trans (hint_bd hcfg.hN (pts i))
            have htri := abs_sub
              (∑ j : Fin N, Dᶜ.indicator (fun w' => shortRieszK s (R • (pts i : Amb d) - w')) (R • (x j : Amb d)))
              ((N : ℝ) * ∫ w : S d, Dᶜ.indicator (fun w' => shortRieszK s (R • (pts i : Amb d) - w'))
                (R • (w : Amb d)) ∂(sigma d))
            linarith
          change |ptsEvalOn d N N x Dᶜ (K_near (R • (pts i : Amb d)))| ≤ _
          rw [hpt_eq, ptsEvalOn_add hsh_i hsum_i]
          have htri := abs_add_le
            (ptsEvalOn d N N x Dᶜ (fun w' => shortRieszK s (R • (pts i : Amb d) - w')))
            (ptsEvalOn d N N x Dᶜ (fun w' => ∑ k ∈ Finset.range (dyadicN W),
              rieszShellK s ((2 : ℝ) ^ (k + 1)) (R • (pts i : Amb d) - w')))
          have hb_mul : (C_sum + C_int) * 1 ≤ (C_sum + C_int) * b :=
            mul_le_mul_of_nonneg_left hb_ge1 (by positivity)
          linarith
        have h2 : |P_far0 (R • (pts i : Amb d))| ≤ C_far * b := by
          have hosc := (hfar_bd hcfg hz hW1 hWR).1 (R • (pts i : Amb d)) (hD_2W _ (hmem i))
          have hW_le1 : W ^ (α - p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hW1 (by dsimp only [α]; linarith)
          calc |P_far0 (R • (pts i : Amb d))| ≤ C_far * W ^ (α - p) := hosc
            _ ≤ C_far * 1 := mul_le_mul_of_nonneg_left hW_le1 hC_far.le
            _ ≤ C_far * b := mul_le_mul_of_nonneg_left hb_ge1 hC_far.le
        calc |P_near (R • (pts i : Amb d)) + P_far0 (R • (pts i : Amb d))|
            ≤ |P_near (R • (pts i : Amb d))| + |P_far0 (R • (pts i : Amb d))| := abs_add_le _ _
          _ ≤ ((C_sum + C_int + C_sh_pot * C_cmp) + C_far) * b := by linarith
      have hQ_i : ∀ i : Fin n, (N : ℝ) * ∫ w : S d, D.indicator (fun b => ‖R • (pts i : Amb d) - b‖ ^ (-s))
          (R • (w : Amb d)) ∂(sigma d) ≤ C_cap * W ^ α := fun i =>
        eaBall_riesz_pot_bound hd hcfg.hN hsd hz hUz hW1 hWR subset_rfl hD_meas (hmem i)
      exact competitor_repair_del_core hs_pos hp_pos hW1 hc_vol (by positivity) hC_cap hCZ
        hC_pot hC_sum hC_int hC_sh_pot hC_cmp hC_far hb_ge1 rfl rfl rfl
        hmn hinj hmem hm_disc hpot_i hext_i hQ_i
    · -- Case 2: Equal cardinality (`m = n`)
      subst hmn
      refine ⟨pts, hinj, hmem, ?_⟩
      have hr0 : r = 0 := by dsimp only [r]; simp
      rw [hr0]; simp
    · -- Case 3: Addition repair (`n < m`)
      exact competitor_repair_add_case hd hs_pos hsd hp_lo hcfg hz hUz hW1 hWR hc_vol (by positivity)
        hC_cap hC_sh_pot hC_int hC_far hrc_pos rfl rfl rfl rfl rfl rfl hinj hmem hEZ hEx_c hNvol hm_disc
        hsh_pot_bd hint_bd hpk_bd (hfar_bd hcfg hz hW1 hWR).1 hPnear_int hPfar_int hnm
  -- Combine `minimizer_local_comparison`, `hrep`, `hPext_x`, `hPext_Z`
  obtain ⟨pts', hinj', hmem', hrep_le⟩ := hrep
  have hmin_cmp := minimizer_local_comparison hd hs_pos hsd hcfg hz hUz hW1 hWR pts' hinj' hmem'
  have htot_ext : 2 * |ptsEvalOn d N n pts D P_ext0| + 2 * |ptsEvalOn d N N x D P_ext0| ≤
      (C_Z + 1) * (C_ext_eval * energyErr d a_exp W) := by
    have h1 : C_cross * (C_Z * C_cmp + 1) + C_far * C_Z ≤ (C_Z + 1) * (C_cross * (C_cmp + 1) + C_far) := by
      have ha : C_Z * C_cmp + 1 ≤ (C_Z + 1) * (C_cmp + 1) := by
        have : 0 ≤ C_Z + C_cmp := by positivity
        linarith [show (C_Z + 1) * (C_cmp + 1) = C_Z * C_cmp + C_Z + C_cmp + 1 by ring]
      have hb : C_far * C_Z ≤ (C_Z + 1) * C_far := by
        linarith [show (C_Z + 1) * C_far = C_far * C_Z + C_far by ring]
      have hc := mul_le_mul_of_nonneg_left ha hC_cross.le
      linarith
    have h2 : C_cross * (C_ball * C_cmp + 1) + C_far * C_ball ≤
        (C_Z + 1) * (C_cross * (C_ball * C_cmp + 1) + C_far * C_ball) :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    dsimp only [C_ext_eval]
    have h1' := mul_le_mul_of_nonneg_right h1 hE_nn
    have h2' := mul_le_mul_of_nonneg_right h2 hE_nn
    linarith [hPext_x, hPext_Z]
  have ha_eq : a_exp' = a_exp := rfl
  have hα_eq : α' = α := rfl
  rw [ha_eq, hα_eq]
  have hle_ext : C_ext_eval ≤ C_cmp_e := (le_max_left _ _).trans (by dsimp only [C_cmp_e]; linarith)
  have hle_rb : max C_del_rb C_add_rb ≤ C_cmp_e :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (by dsimp only [C_cmp_e]; linarith)
  have hle_r2 : max C_del_r2 C_add_r2 ≤ C_cmp_e :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (by dsimp only [C_cmp_e]; linarith)
  have hr_nn : 0 ≤ r := abs_nonneg _
  have hrb_nn : 0 ≤ r * b := mul_nonneg hr_nn (by linarith)
  have hr2_nn : 0 ≤ r ^ 2 * W ^ (α - (d : ℝ)) := by positivity
  have hstep1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_ext hE_nn) (by linarith : 0 ≤ C_Z + 1)
  have hstep2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_rb hrb_nn) (by linarith : 0 ≤ C_Z + 1)
  have hstep3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle_r2 hr2_nn) (by linarith : 0 ≤ C_Z + 1)
  have habs_x : -|ptsEvalOn d N N x D P_ext0| ≤ ptsEvalOn d N N x D P_ext0 := neg_abs_le _
  have habs_Z : ptsEvalOn d N n pts D P_ext0 ≤ |ptsEvalOn d N n pts D P_ext0| := le_abs_self _
  linarith [hmin_cmp, hrep_le, htot_ext, hstep1, hstep2, hstep3]

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
