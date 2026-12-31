import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedAux
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCount

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

/-! ## Section 1: Dyadic Riesz Shell Decomposition and Short-Range Kernel -/

noncomputable def rieszShellK {d : ℕ} (s r : ℝ) (w : Amb d) : ℝ :=
  shellBump (‖w‖ / r) * ‖w‖ ^ (-s)

noncomputable def shortRieszK {d : ℕ} (s : ℝ) (w : Amb d) : ℝ :=
  stressChi ‖w‖ * ‖w‖ ^ (-s)

lemma rieszShellK_zero {d : ℕ} (s r : ℝ) : rieszShellK (d := d) s r 0 = 0 := by
  unfold rieszShellK
  rw [norm_zero, zero_div, shellBump_zero_of_abs_le_half (by norm_num), zero_mul]

lemma rieszShellK_supp {d : ℕ} {s r : ℝ} (hr : 0 < r) {w : Amb d}
    (hw : ‖w‖ ≤ r / 2 ∨ 2 * r ≤ ‖w‖) : rieszShellK s r w = 0 := by
  unfold rieszShellK
  rcases hw with h1 | h2
  · have habs : |‖w‖ / r| ≤ 1 / 2 := by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg w) hr.le), div_le_iff₀ hr]; linarith
    rw [shellBump_zero_of_abs_le_half habs, zero_mul]
  · have habs : 2 ≤ |‖w‖ / r| := by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg w) hr.le), le_div_iff₀ hr]; linarith
    rw [shellBump_zero_of_two_le_abs habs, zero_mul]

lemma c_ea'_le_one_eighth {d : ℕ} (hd : 2 ≤ d) :
    Part4aEqualAreaAndDiv.c_ea' d ≤ 1 / 8 := by
  unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
  have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
    exact Real.sqrt_le_sqrt (Part4aEqualAreaAndDiv.delta_ea_le d hd)
  linarith

lemma rieszShellK_contDiff {d : ℕ} {s r : ℝ} (hr : 0 < r) :
    ContDiff ℝ ∞ (rieszShellK (d := d) s r) := by
  rw [contDiff_infty]
  intro n
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : ‖w‖ < r / 2
  · have hopen : IsOpen {x : Amb d | ‖x‖ < r / 2} := isOpen_lt continuous_norm continuous_const
    exact contDiffAt_const.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hw) fun x hx => rieszShellK_supp hr (Or.inl (le_of_lt hx)))
  · push Not at hw
    have hw_ne : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; linarith
    have hsb : ContDiffAt ℝ (n : ℕ) (fun x : Amb d => shellBump (‖x - 0‖ / r)) w :=
      ((shell_bump_contDiff (0 : Amb d) r).of_le (by simp)).contDiffAt
    have hnsq : ContDiffAt ℝ (n : ℕ) (fun x : Amb d => ‖x‖ ^ 2) w :=
      ((contDiff_norm_sq ℝ).of_le le_top).contDiffAt
    have hpos : (0 : ℝ) < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hrpow : ContDiffAt ℝ (n : ℕ) ((fun t : ℝ => t ^ (-s / 2)) ∘ fun x : Amb d => ‖x‖ ^ 2) w :=
      (Real.contDiffAt_rpow_const (n := n) (p := -s / 2) (Or.inl hpos.ne')).comp w hnsq
    change ContDiffAt ℝ (n : ℕ) (fun x : Amb d => (‖x‖ ^ 2) ^ (-s / 2)) w at hrpow
    have heq : (fun x : Amb d => shellBump (‖x - 0‖ / r) * (‖x‖ ^ 2) ^ (-s / 2)) = rieszShellK s r := by
      ext x
      simp only [sub_zero, rieszShellK]
      congr 1
      rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x)]
      congr 1; ring
    rw [← heq]
    exact hsb.mul hrpow

lemma rieszShellK_iteratedFDeriv_bound {d : ℕ} (s : ℝ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {r : ℝ}, 0 < r → ∀ j ≤ k, ∀ w : Amb d,
      ‖iteratedFDeriv ℝ j (rieszShellK (d := d) s r) w‖ ≤ C * r ^ (-s) * r ^ (-(j : ℝ)) := by
  obtain ⟨C_sb, hC_sb, hsb⟩ := shell_bump_iteratedFDeriv_bound (E := Amb d) k
  obtain ⟨C_rp, hC_rp, hrp⟩ := norm_sub_rpow_iteratedFDeriv_bound (E := Amb d) (-s) k
  set C : ℝ := (2 ^ k : ℝ) * C_sb * C_rp
  have hC_ge : 1 ≤ C :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow) hC_sb) hC_rp
  refine ⟨C, hC_ge, fun {r} hr j hj w => ?_⟩
  by_cases hw_lo : ‖w‖ < r / 2
  · have hopen : IsOpen {x : Amb d | ‖x‖ < r / 2} := isOpen_lt continuous_norm continuous_const
    have hev : rieszShellK s r =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hw_lo) fun x hx => rieszShellK_supp hr (Or.inl (le_of_lt hx))
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => simp; positivity
    | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
  · by_cases hw_hi : 2 * r < ‖w‖
    · have hopen : IsOpen {x : Amb d | 2 * r < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have hev : rieszShellK s r =ᶠ[𝓝 w] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hw_hi) fun x hx => rieszShellK_supp hr (Or.inr (le_of_lt hx))
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => simp; positivity
      | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
    · push Not at hw_lo hw_hi
      set U : Set (Amb d) := {x : Amb d | (1 / 4) * r < ‖x‖ ∧ ‖x‖ < 4 * r}
      have hU_open : IsOpen U :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have hw_U : w ∈ U := ⟨by linarith, by linarith⟩
      have hf1 : ContDiffOn ℝ (k : ℕ) (fun x : Amb d => shellBump (‖x - 0‖ / r)) U :=
        ((shell_bump_contDiff (0 : Amb d) r).of_le (by simp)).contDiffOn
      have hf2 : ContDiffOn ℝ (k : ℕ) (fun x : Amb d => ‖x - 0‖ ^ (-s)) U := by
        intro x hx
        have hx_lo : (1 / 4) * r < ‖x‖ := hx.1
        have hx_ne : x ≠ 0 := fun h => by rw [h, norm_zero] at hx_lo; linarith
        have hpos : (0 : ℝ) < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
        have hcd : ContDiffAt ℝ (k : ℕ) ((fun t : ℝ => t ^ (-s / 2)) ∘ fun y : Amb d => ‖y‖ ^ 2) x :=
          (Real.contDiffAt_rpow_const (n := k) (p := -s / 2) (Or.inl hpos.ne')).comp x
            ((contDiff_norm_sq ℝ).of_le le_top).contDiffAt
        change ContDiffAt ℝ (k : ℕ) (fun y : Amb d => (‖y‖ ^ 2) ^ (-s / 2)) x at hcd
        have heq : (fun y : Amb d => (‖y‖ ^ 2) ^ (-s / 2)) = fun y : Amb d => ‖y - 0‖ ^ (-s) := by
          ext y; simp only [sub_zero]
          rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
          congr 1; ring
        rw [heq] at hcd
        exact hcd.contDiffWithinAt
      have heq_f : rieszShellK s r = fun x : Amb d => shellBump (‖x - 0‖ / r) * ‖x - 0‖ ^ (-s) := by
        ext x; simp [rieszShellK]
      rw [heq_f]
      have hmul := norm_iteratedFDeriv_mul_rescaled_on (Bf := C_sb) (Bg := C_rp * r ^ (-s))
        hU_open hr (by positivity) (by positivity)
        hf1 hf2 hw_U
        (fun i hi => hsb 0 r hr i hi w)
        (fun i hi => by
          have h1 := hrp 0 w r hr (by rw [sub_zero]; linarith) (by rw [sub_zero]; linarith) i hi
          have hpow : r ^ (-s - (i : ℝ)) = r ^ (-s) * r ^ (-(i : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add hr]
          rw [hpow] at h1
          exact h1.trans_eq (by ring))
        hj
      refine hmul.trans_eq ?_; ring

lemma riesz_telescoping {d : ℕ} {s : ℝ} {M : ℕ} {w : Amb d}
    (hw_le : ‖w‖ ≤ (2 : ℝ) ^ M) :
    ‖w‖ ^ (-s) = shortRieszK s w + ∑ k ∈ Finset.range M, rieszShellK s ((2 : ℝ) ^ (k + 1)) w := by
  have h1 : stressChi (‖w‖ / (2 : ℝ) ^ M) = 1 :=
    stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hw_le)
  have ht := shellBump_telescoping ‖w‖ M
  rw [h1] at ht
  unfold shortRieszK rieszShellK
  rw [← Finset.sum_mul, ← add_mul, ← ht, one_mul]

lemma riesz_tail_telescoping {d : ℕ} {s : ℝ} {L M : ℕ} (hLM : L ≤ M) {w : Amb d}
    (hw_le : ‖w‖ ≤ (2 : ℝ) ^ M) :
    (1 - stressChi (‖w‖ / (2 : ℝ) ^ L)) * ‖w‖ ^ (-s) =
      ∑ k ∈ Finset.Ico L M, rieszShellK s ((2 : ℝ) ^ (k + 1)) w := by
  have h1 : stressChi (‖w‖ / (2 : ℝ) ^ M) = 1 :=
    stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hw_le)
  have hM := shellBump_telescoping ‖w‖ M
  have hL := shellBump_telescoping ‖w‖ L
  have hIco : ∑ k ∈ Finset.Ico L M, shellBump (‖w‖ / (2 : ℝ) ^ (k + 1)) =
      (∑ k ∈ Finset.range M, shellBump (‖w‖ / (2 : ℝ) ^ (k + 1))) -
      (∑ k ∈ Finset.range L, shellBump (‖w‖ / (2 : ℝ) ^ (k + 1))) := by
    have hadd := Finset.sum_range_add_sum_Ico (fun k => shellBump (‖w‖ / (2 : ℝ) ^ (k + 1))) hLM
    linarith
  have hcoeff : 1 - stressChi (‖w‖ / (2 : ℝ) ^ L) =
      ∑ k ∈ Finset.Ico L M, shellBump (‖w‖ / (2 : ℝ) ^ (k + 1)) := by
    rw [hIco]; linarith
  unfold rieszShellK
  rw [← Finset.sum_mul, hcoeff]

lemma shortRieszK_nonneg {d : ℕ} (s : ℝ) (w : Amb d) : 0 ≤ shortRieszK s w :=
  mul_nonneg (stressChi_nonneg _) (Real.rpow_nonneg (norm_nonneg w) _)

lemma shortRieszK_le {d : ℕ} (s : ℝ) (w : Amb d) : shortRieszK s w ≤ ‖w‖ ^ (-s) := by
  unfold shortRieszK
  exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg w) _) (stressChi_le_one _)

lemma shortRieszK_zero_of_two_le {d : ℕ} (s : ℝ) {w : Amb d} (hw : 2 ≤ ‖w‖) :
    shortRieszK s w = 0 := by
  unfold shortRieszK
  rw [stressChi_zero_of_two_le hw, zero_mul]

lemma shortRieszK_self {d : ℕ} {s : ℝ} (hs : 0 < s) : shortRieszK (d := d) s 0 = 0 := by
  unfold shortRieszK
  rw [norm_zero, Real.zero_rpow (by linarith), mul_zero]

lemma riesz_self_zero {d : ℕ} {s : ℝ} (hs : 0 < s) : ‖(0 : Amb d)‖ ^ (-s) = 0 := by
  rw [norm_zero, Real.zero_rpow (by linarith)]

/-! ## Section 2: Short-Range Integral, Separation Sum, and Equal-Area Volume Bounds -/

lemma shortRieszK_integral_bound {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (_hs_pos : 0 < s) (hsd : s < (d : ℝ)) :
    ∃ C_int : ℝ, 0 < C_int ∧
      ∀ {N : ℕ} (_ : 2 ≤ N) (a : S d),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        (N : ℝ) * ∫ y : S d, shortRieszK s (R • (a : Amb d) - R • (y : Amb d)) ∂(sigma d) ≤ C_int := by
  set C1 : ℝ := (2 : ℝ) ^ ((d : ℝ) - s) * (((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹)
  set C2 : ℝ := (2 : ℝ) ^ (d : ℝ) * uniformPotential d s
  set C_int : ℝ := max C1 C2
  have hC_pos : 0 < C_int := lt_of_lt_of_le
    (mul_pos (by positivity) (uniformPotential_pos hd hsd)) (le_max_right _ _)
  refine ⟨C_int, hC_pos, fun {N} hN a => ?_⟩
  intro R
  have hR_pos : 0 < R := scaleR_pos hN
  have hRd : R ^ d = (N : ℝ) := scaleR_pow_d (by omega) hN
  have hR_pow_d : R ^ (d : ℝ) = (N : ℝ) := by rw [Real.rpow_natCast, hRd]
  have hsub_norm : ∀ y : S d, ‖R • (a : Amb d) - R • (y : Amb d)‖ = R * ‖(y : Amb d) - (a : Amb d)‖ := fun y => by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, norm_sub_rev]
  have hdom : ∀ y : S d, shortRieszK s (R • (a : Amb d) - R • (y : Amb d)) ≤
      R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) := fun y => by
    refine (shortRieszK_le s _).trans_eq ?_
    rw [hsub_norm y, Real.mul_rpow hR_pos.le (norm_nonneg _)]
  have hint_full : Integrable (fun y : S d => R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s)) (sigma d) :=
    (integral_riesz_sigma hd hsd a).1.const_mul (R ^ (-s))
  by_cases hR1 : 1 ≤ R
  · -- `2 / R ≤ 2`, so use `integral_riesz_cap_le`
    set S_cap : Set (S d) := {y : S d | ‖(y : Amb d) - (a : Amb d)‖ ≤ 2 / R}
    have hS_meas : MeasurableSet S_cap :=
      (isClosed_le (continuous_norm.comp (continuous_subtype_val.sub continuous_const)) continuous_const).measurableSet
    have hdom_cap : ∀ y : S d, shortRieszK s (R • (a : Amb d) - R • (y : Amb d)) ≤
        S_cap.indicator (fun y : S d => R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s)) y := fun y => by
      by_cases hy : y ∈ S_cap
      · rw [Set.indicator_of_mem hy]; exact hdom y
      · rw [Set.indicator_of_notMem hy]
        have hgt : 2 / R < ‖(y : Amb d) - (a : Amb d)‖ := by simpa [S_cap] using hy
        have h2 : 2 ≤ ‖R • (a : Amb d) - R • (y : Amb d)‖ := by
          rw [hsub_norm y]; exact le_of_lt ((div_lt_iff₀ hR_pos).mp hgt |>.trans_eq (mul_comm _ _))
        rw [shortRieszK_zero_of_two_le s h2]
    have hint_le : ∫ y : S d, shortRieszK s (R • (a : Amb d) - R • (y : Amb d)) ∂(sigma d) ≤
        R ^ (-s) * ∫ y in S_cap, ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) ∂(sigma d) := by
      have h1 := integral_mono_of_nonneg (Eventually.of_forall fun y => shortRieszK_nonneg s _)
        (hint_full.indicator hS_meas) (Eventually.of_forall hdom_cap)
      rw [integral_indicator hS_meas, integral_const_mul] at h1
      exact h1
    have hcap := integral_riesz_cap_le hd hsd a (r := 2 / R) (by positivity)
      ((div_le_iff₀ hR_pos).mpr (by linarith))
    have hR_cancel : (N : ℝ) * (R ^ (-s) * (2 / R) ^ ((d : ℝ) - s)) = (2 : ℝ) ^ ((d : ℝ) - s) := by
      rw [← hR_pow_d, Real.div_rpow (by norm_num) hR_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hR_pos.le]
      calc R ^ (d : ℝ) * (R ^ (-s) * ((2 : ℝ) ^ ((d : ℝ) - s) * R ^ (-((d : ℝ) - s))))
          = (2 : ℝ) ^ ((d : ℝ) - s) * (R ^ (d : ℝ) * R ^ (-s) * R ^ (-((d : ℝ) - s))) := by ring
        _ = (2 : ℝ) ^ ((d : ℝ) - s) * R ^ ((d : ℝ) + (-s) + -((d : ℝ) - s)) := by
            rw [← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]
        _ = (2 : ℝ) ^ ((d : ℝ) - s) := by
            have : (d : ℝ) + (-s) + -((d : ℝ) - s) = 0 := by ring
            rw [this, Real.rpow_zero, mul_one]
    have hstep1 : (N : ℝ) * ∫ y : S d, shortRieszK s (R • (a : Amb d) - R • (y : Amb d)) ∂(sigma d) ≤ C1 := by
      calc (N : ℝ) * ∫ y : S d, shortRieszK s (R • (a : Amb d) - R • (y : Amb d)) ∂(sigma d)
          ≤ (N : ℝ) * (R ^ (-s) * ∫ y in S_cap, ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) ∂(sigma d)) :=
            mul_le_mul_of_nonneg_left hint_le (Nat.cast_nonneg N)
        _ ≤ (N : ℝ) * (R ^ (-s) * (((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹ *
              (2 / R) ^ ((d : ℝ) - s))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap (by positivity)) (Nat.cast_nonneg N)
        _ = ((N : ℝ) * (R ^ (-s) * (2 / R) ^ ((d : ℝ) - s))) *
              (((d : ℝ) - s)⁻¹ * (capArea d 2)⁻¹) := by ring
        _ = C1 := by rw [hR_cancel]
    exact hstep1.trans (le_max_left _ _)
  · -- Impossible since `1 ≤ R` for `2 ≤ N`, kept for completeness
    exfalso; linarith [scaleR_ge_one (d := d) hN]

lemma shortRieszK_sum_bound {d : ℕ} (hd : 2 ≤ d) {s c_sep : ℝ} (hs_pos : 0 < s) (hc_sep : 0 < c_sep) :
    ∃ C_sum : ℝ, 0 < C_sum ∧
      ∀ {N n : ℕ} (_ : 2 ≤ N) {pts : Fin n → S d},
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        (∀ i j : Fin n, i ≠ j → c_sep ≤ ‖R • (pts i : Amb d) - R • (pts j : Amb d)‖) →
        ∀ (a : S d),
          (∑ j : Fin n, if pts j ≠ a ∧ c_sep ≤ ‖R • (a : Amb d) - R • (pts j : Amb d)‖
            then shortRieszK s (R • (a : Amb d) - R • (pts j : Amb d)) else 0) ≤ C_sum := by
  obtain ⟨C_pk, hC_pk, hpk⟩ := packing_card_le_ball hd
  set r_sep : ℝ := min c_sep 2
  have hr_pos : 0 < r_sep := lt_min hc_sep (by norm_num)
  set C_sum : ℝ := (C_pk * (2 / r_sep) ^ d) * c_sep ^ (-s)
  have hC_pos : 0 < C_sum := by positivity
  refine ⟨C_sum, hC_pos, fun {N n} hN {pts} => ?_⟩
  intro R hsep a
  have hR_pos : 0 < R := scaleR_pos hN
  have hR_ge1 : 1 ≤ R := scaleR_ge_one hN
  set J : Finset (Fin n) := Finset.univ.filter
    (fun j => pts j ≠ a ∧ c_sep ≤ ‖R • (a : Amb d) - R • (pts j : Amb d)‖ ∧
      ‖R • (a : Amb d) - R • (pts j : Amb d)‖ ≤ 2)
  have hsum_eq : (∑ j : Fin n, if pts j ≠ a ∧ c_sep ≤ ‖R • (a : Amb d) - R • (pts j : Amb d)‖
        then shortRieszK s (R • (a : Amb d) - R • (pts j : Amb d)) else 0) =
      ∑ j ∈ J, shortRieszK s (R • (a : Amb d) - R • (pts j : Amb d)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : pts j ≠ a ∧ c_sep ≤ ‖R • (a : Amb d) - R • (pts j : Amb d)‖
    · by_cases h2 : ‖R • (a : Amb d) - R • (pts j : Amb d)‖ ≤ 2
      · simp [h1, h2]
      · push Not at h2
        simp [h1, not_le.mpr h2, shortRieszK_zero_of_two_le s h2.le]
    · simp only [h1, ite_false]
      split_ifs with h2
      · exact absurd ⟨h2.1, h2.2.1⟩ h1
      · rfl
  rw [hsum_eq]
  have hJ_inj : Set.InjOn pts (J : Set (Fin n)) := by
    intro i hi j hj hij
    by_contra hne
    have hs := hsep i j hne
    rw [hij, sub_self, norm_zero] at hs; linarith
  set A_pts : Finset (S d) := J.image pts
  have hcard_eq : J.card = A_pts.card := (Finset.card_image_of_injOn hJ_inj).symm
  have hcard_le : (J.card : ℝ) ≤ C_pk * (2 / r_sep) ^ d := by
    rw [hcard_eq]
    have hrR_le2 : r_sep / R ≤ 2 := by
      rw [div_le_iff₀ hR_pos]; linarith [min_le_right c_sep (2 : ℝ)]
    have hpack := hpk a (r_sep / R) (2 / R) A_pts (div_pos hr_pos hR_pos) hrR_le2
      (div_le_div_of_nonneg_right (min_le_right c_sep 2) hR_pos.le)
      (fun b hb => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        have hj' := (Finset.mem_filter.mp hj).2.2.2
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, norm_sub_rev] at hj'
        exact (le_div_iff₀ hR_pos).mpr (by linarith))
      (fun b hb c hc hbc => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
        have hij : i ≠ j := fun h => hbc (congr_arg pts h)
        have hs := hsep i j hij
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos] at hs
        have hmin : r_sep ≤ R * ‖(pts i : Amb d) - (pts j : Amb d)‖ := (min_le_left _ _).trans hs
        exact (div_le_iff₀ hR_pos).mpr (by linarith))
    refine hpack.trans_eq ?_
    have hdiv : (2 / R) / (r_sep / R) = 2 / r_sep := by field_simp [hR_pos.ne', hr_pos.ne']
    rw [hdiv]
  have heach : ∀ j ∈ J, shortRieszK s (R • (a : Amb d) - R • (pts j : Amb d)) ≤ c_sep ^ (-s) := fun j hj => by
    refine (shortRieszK_le s _).trans ?_
    exact Real.rpow_le_rpow_of_nonpos hc_sep (Finset.mem_filter.mp hj).2.2.1 (by linarith)
  calc ∑ j ∈ J, shortRieszK s (R • (a : Amb d) - R • (pts j : Amb d))
      ≤ ∑ _j ∈ J, c_sep ^ (-s) := Finset.sum_le_sum heach
    _ = (J.card : ℝ) * c_sep ^ (-s) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C_pk * (2 / r_sep) ^ d) * c_sep ^ (-s) := mul_le_mul_of_nonneg_right hcard_le (by positivity)

/-- Exact volume of an equal-area ball `eaBall z U R W` under `N * sigma d`. -/
lemma eaBall_N_sigma_real {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW0 : 0 ≤ W) (hW_lt : W < Part4aEqualAreaAndDiv.c_ea d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    (N : ℝ) * (sigma d).real {y : S d | R • (y : Amb d) ∈ eaBall d z U R W} =
      (sphereArea d)⁻¹ * volume.real (Metric.closedBall (0 : Ed d) 1) * W ^ d := by
  intro R
  have hR_pos : 0 < R := scaleR_pos hN
  have hmeas_E : MeasurableSet (eaBall d z U R W) := by
    rw [eaBall_eq_ellipsoidCut_zero]
    exact measurableSet_ellipsoidCut hd hz hUz hR_pos hW_lt.le 0 Fin.elim0
  set S_ball : Set (S d) := {y : S d | R • (y : Amb d) ∈ eaBall d z U R W}
  have hS_meas : MeasurableSet S_ball := (continuous_subtype_val.const_smul R).measurable hmeas_E
  have h1 : (sigma d).real S_ball = ∫ y : S d, (eaBall d z U R W).indicator (fun _ => (1 : ℝ)) (R • (y : Amb d)) ∂(sigma d) := by
    have hind : (fun y : S d => (eaBall d z U R W).indicator (fun _ => (1 : ℝ)) (R • (y : Amb d))) =
        S_ball.indicator (fun _ => (1 : ℝ)) := by
      ext y; by_cases hy : R • (y : Amb d) ∈ eaBall d z U R W
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ S_ball from hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ S_ball from hy)]
    rw [hind, integral_indicator_const 1 hS_meas, smul_eq_mul, mul_one]
  rw [h1]
  have hsupp : ∀ x : Amb d, x ∉ Part4aEqualAreaAndDiv.eaChart d z U R ''
      Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) →
      (eaBall d z U R W).indicator (fun _ => (1 : ℝ)) x = 0 := fun x hx => by
    apply Set.indicator_of_notMem
    intro hm; apply hx
    exact Set.image_mono (Metric.closedBall_subset_ball hW_lt) hm
  rw [eaChart_N_sigma_integral hd hN hz hUz hsupp]
  have hint_eq : ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
      (eaBall d z U R W).indicator (fun _ => (1 : ℝ)) (Part4aEqualAreaAndDiv.eaChart d z U R u) =
      volume.real (Metric.closedBall (0 : Ed d) W) := by
    have hpt : ∀ u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
        (eaBall d z U R W).indicator (fun _ => (1 : ℝ)) (Part4aEqualAreaAndDiv.eaChart d z U R u) =
          (Metric.closedBall (0 : Ed d) W).indicator (fun _ => (1 : ℝ)) u := by
      intro u hu
      have hu_cb := Metric.ball_subset_closedBall hu
      have hiff : Part4aEqualAreaAndDiv.eaChart d z U R u ∈ eaBall d z U R W ↔
          u ∈ Metric.closedBall (0 : Ed d) W := by
        constructor
        · rintro ⟨u', hu', heq⟩
          have hu'_cb := Metric.closedBall_subset_closedBall hW_lt.le hu'
          have h1 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu_cb
          have h2 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu'_cb
          rw [show u = u' by rw [← h1, ← h2, heq]]; exact hu'
        · exact fun h => ⟨u, h, rfl⟩
      by_cases h : u ∈ Metric.closedBall (0 : Ed d) W
      · rw [Set.indicator_of_mem (hiff.mpr h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (mt hiff.mp h), Set.indicator_of_notMem h]
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet hpt,
      ← integral_indicator Metric.isOpen_ball.measurableSet]
    have hcomp : (Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)).indicator
        ((Metric.closedBall (0 : Ed d) W).indicator (fun _ => (1 : ℝ))) =
        (Metric.closedBall (0 : Ed d) W).indicator (fun _ => (1 : ℝ)) := by
      ext u
      by_cases hu : u ∈ Metric.closedBall (0 : Ed d) W
      · rw [Set.indicator_of_mem (Metric.closedBall_subset_ball hW_lt hu)]
      · by_cases hb : u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)
        · rw [Set.indicator_of_mem hb]
        · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hu]
    rw [hcomp, integral_indicator_const 1 Metric.isClosed_closedBall.measurableSet, smul_eq_mul, mul_one]
  rw [hint_eq, volume_real_closedBall_ed d 0 hW0]; ring

/-- Packing bound for `r`-separated points inside `eaBall z U R W`: count `≤ C * (W / r) ^ d`. -/
lemma eaBall_packing_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_bp : ℝ, 0 < C_bp ∧
      ∀ {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {R W r : ℝ} (_ : 0 < R) (_ : 0 < W) (_ : W ≤ Part4aEqualAreaAndDiv.c_ea d * R)
        (_ : 0 < r) (_ : r ≤ 4 * W)
        (A : Finset (S d)),
        (∀ a ∈ A, R • (a : Amb d) ∈ eaBall d z U R W) →
        (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r ≤ ‖R • (a : Amb d) - R • (b : Amb d)‖) →
        (A.card : ℝ) ≤ C_bp * (W / r) ^ d := by
  set C_bp : ℝ := (8 : ℝ) ^ d
  refine ⟨C_bp, by positivity, fun {z} hz {U} hUz {R W r} hR hW hW_cea hr hr4W A hA_mem hA_sep => ?_⟩
  let uOf : S d → Ed d := fun a => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (a : Amb d))
  have hA_u : ∀ a ∈ A, uOf a ∈ Metric.closedBall (0 : Ed d) W ∧
      Part4aEqualAreaAndDiv.eaChart d z U R (uOf a) = R • (a : Amb d) := by
    intro a ha
    obtain ⟨u, hu, heq⟩ := hA_mem a ha
    have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
      Metric.closedBall_subset_closedBall hW_cea hu
    have hinv : uOf a = u := by
      dsimp only [uOf]; rw [← heq]
      exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR hu_cb
    rw [hinv]; exact ⟨hu, heq⟩
  have hA_inj : Set.InjOn uOf (A : Set (S d)) := by
    intro a ha b hb hab
    have hsm : R • (a : Amb d) = R • (b : Amb d) := by
      rw [← (hA_u a ha).2, ← (hA_u b hb).2, hab]
    exact Subtype.ext (smul_right_injective (Amb d) hR.ne' hsm)
  set F : Finset (Ed d) := A.image uOf
  have hcard : A.card = F.card := (Finset.card_image_of_injOn hA_inj).symm
  rw [hcard]
  have hpack := packing_ed_by_volume (d := d) (by omega) (r := r / 2) (by positivity)
    (E := Metric.closedBall (0 : Ed d) (2 * W)) F
    (fun u hu v hv huv => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have hab : a ≠ b := fun h => huv (congr_arg uOf h)
      have ha_cb := Metric.closedBall_subset_closedBall hW_cea (hA_u a ha).1
      have hb_cb := Metric.closedBall_subset_closedBall hW_cea (hA_u b hb).1
      have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR ha_cb hb_cb).2
      rw [(hA_u a ha).2, (hA_u b hb).2] at hbil
      linarith [hA_sep a ha b hb hab])
    (fun u hu x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      have huW : ‖uOf a‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using (hA_u a ha).1
      have hxu : ‖x - uOf a‖ < r / 4 := by
        have : ‖x - uOf a‖ < (r / 2) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        linarith
      simp only [Metric.mem_closedBall, dist_zero_right]
      have htri := norm_add_le (x - uOf a) (uOf a)
      rw [sub_add_cancel] at htri; linarith)
    measure_closedBall_lt_top.ne
  have hpos : 0 < ((r / 2) / 2) ^ d * volume.real (Metric.closedBall (0 : Ed d) 1) :=
    mul_pos (by positivity) (volume_real_unit_closedBall_ed_pos d)
  rw [← mul_le_mul_iff_left₀ hpos]
  refine hpack.trans_eq ?_
  rw [volume_real_closedBall_ed d 0 (by positivity)]
  have hr_ne : r ≠ 0 := hr.ne'
  have hmul : (8 : ℝ) ^ d * (W / r) ^ d * ((r / 2) / 2) ^ d = (2 * W) ^ d := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hr_ne]; ring
  calc (2 * W) ^ d * volume.real (Metric.closedBall (0 : Ed d) 1)
      = ((8 : ℝ) ^ d * (W / r) ^ d * ((r / 2) / 2) ^ d) * volume.real (Metric.closedBall (0 : Ed d) 1) := by rw [hmul]
    _ = ((8 : ℝ) ^ d * (W / r) ^ d) * (((r / 2) / 2) ^ d * volume.real (Metric.closedBall (0 : Ed d) 1)) := by ring

/-! ## Section 3: Master Dyadic Shell Summation Bounds (S4) -/

/-- Single dyadic shell bound for a convolution kernel `H (a - b)` using `exists_sphere_pou`
and `ptsDoubleOn_conv_pair_bound`, parametrized by an upper bound `N_net` on the size of
any `(r / R)`-separated net in the active region of `E₁`. -/
theorem ptsDoubleOn_conv_shell_bound {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C_sh : ℝ, 1 ≤ C_sh ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {p C₁ C₂ : ℝ} (_ : 0 ≤ p) {E₁ E₂ : Set (Amb d)}
        (_ : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
        (_ : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
        {r M_H N_net : ℝ}
        (_ : 1 ≤ r) (_ : 8 * r ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (_ : 0 ≤ M_H) (_ : 0 ≤ N_net)
        {H : Amb d → ℝ}
        (_ : ContDiff ℝ ((2 * m : ℕ) : ℕ) H)
        (_ : H 0 = 0)
        (_ : ∀ w : Amb d, 2 * r < ‖w‖ → H w = 0)
        (_ : ∀ k ≤ 2 * m, ∀ w : Amb d, ‖iteratedFDeriv ℝ k H w‖ ≤ M_H * r ^ (-(k : ℝ))),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let E_act : Set (S d) := {y : S d | R • (y : Amb d) ∈ E₁ ∧
          ∃ y₂ : S d, R • (y₂ : Amb d) ∈ E₂ ∧ ‖R • (y : Amb d) - R • (y₂ : Amb d)‖ ≤ 2 * r}
        (∀ A : Finset (S d), (∀ a ∈ A, a ∈ E_act) →
          (∀ a ∈ A, ∀ b ∈ A, a ≠ b → r / R ≤ ‖(a : Amb d) - (b : Amb d)‖) →
          (A.card : ℝ) ≤ N_net) →
        |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => H (a - b))| ≤
          C_sh * C₁ * C₂ * M_H * N_net * r ^ (2 * ((d : ℝ) - p)) := by
  obtain ⟨C_pou, hC_pou, hpou⟩ := exists_sphere_pou hd m
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m
  set C_sh : ℝ := (2 ^ m : ℝ) ^ 2 * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
    ((8 : ℝ) ^ (2 * m)) * (8 : ℝ) ^ (2 * (d : ℝ))
  have hC_sh_ge : 1 ≤ C_sh := by
    have h1 : (1 : ℝ) ≤ (2 ^ m : ℝ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (2 ^ m) (Nat.one_le_pow m 2 (by norm_num))
    have h2 : (1 : ℝ) ≤ C_pou * (8 ^ m : ℝ) :=
      one_le_mul_of_one_le_of_one_le hC_pou (by exact_mod_cast Nat.one_le_pow m 8 (by norm_num))
    have h3 : (1 : ℝ) ≤ C_rad * (2 ^ m : ℝ) :=
      one_le_mul_of_one_le_of_one_le hC_rad (by exact_mod_cast Nat.one_le_two_pow)
    have h4 : (1 : ℝ) ≤ (8 : ℝ) ^ (2 * m) := one_le_pow₀ (by norm_num)
    have h5 : (1 : ℝ) ≤ (8 : ℝ) ^ (2 * (d : ℝ)) := Real.one_le_rpow (by norm_num) (by positivity)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5
  refine ⟨C_sh, hC_sh_ge, fun {N n₁ n₂} hN {pts₁ pts₂ p C₁ C₂} hp0 {E₁ E₂} hE₁ hE₂
      {r M_H N_net} hr1 h8r3R hM_H hN_net {H} hH_cd hH0 hH_supp hH_bd => ?_⟩
  intro R E_act hnet_bd
  have hR_pos : 0 < R := scaleR_pos hN
  have hr_pos : 0 < r := by linarith
  have hrR_le2 : r / R ≤ 2 := by rw [div_le_iff₀ hR_pos]; linarith
  obtain ⟨A_net, ζ, hA_mem, hA_sep, hζ_cd, hζ_supp, _, hζ_sum, hζ_bd⟩ :=
    hpou E_act R (r / R) hR_pos (div_pos hr_pos hR_pos) hrR_le2
  have hrR_mul : (r / R) * R = r := div_mul_cancel₀ r hR_pos.ne'
  let η : S d → Amb d → ℝ := fun a b => stressChi (‖b - R • (a : Amb d)‖ / (4 * r))
  -- Exact identity: `ptsDoubleOn ... (H (a - b)) = ∑ a ∈ A_net, ptsDoubleOn ... (ζ a x * η a y * H (x - y))`
  have hK_cont : Continuous (Function.uncurry fun x y : Amb d => H (x - y)) :=
    hH_cd.continuous.comp (continuous_fst.sub continuous_snd)
  have hK_a_cont : ∀ a : S d, Continuous (Function.uncurry fun x y : Amb d => ζ a x * η a y * H (x - y)) :=
    fun a => ((((hζ_cd a).continuous.comp continuous_fst).mul
      ((radial_cutoff_contDiff (R • (a : Amb d)) (4 * r)).continuous.comp continuous_snd))).mul hK_cont
  have hdecomp : ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun x y => H (x - y)) =
      ∑ a ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun x y => ζ a x * η a y * H (x - y)) := by
    rw [ptsDoubleOn_eq_iterated_ptsEvalOn hE₁.1 hE₂.1 hK_cont (fun x => by rw [sub_self, hH0])]
    have hpt_inner : ∀ y₁ : S d, R • (y₁ : Amb d) ∈ E₁ →
        ptsEvalOn d N n₂ pts₂ E₂ (fun y => H (R • (y₁ : Amb d) - y)) =
        ∑ a ∈ A_net, ptsEvalOn d N n₂ pts₂ E₂ (fun y => ζ a (R • (y₁ : Amb d)) * η a y * H (R • (y₁ : Amb d) - y)) := by
      intro y₁ hy₁
      rw [← ptsEvalOn_finset_sum A_net (f := fun a y => ζ a (R • (y₁ : Amb d)) * η a y * H (R • (y₁ : Amb d) - y)) fun a _ =>
        integrable_ite_sigma (N := N) hE₂.1
          ((continuous_const.mul (radial_cutoff_contDiff _ _).continuous).mul
            (hH_cd.continuous.comp (continuous_const.sub continuous_id)))]
      refine ptsEvalOn_congr fun y₂ hy₂ => ?_
      change R • (y₂ : Amb d) ∈ E₂ at hy₂
      change H (R • (y₁ : Amb d) - R • (y₂ : Amb d)) =
        ∑ a ∈ A_net, ζ a (R • (y₁ : Amb d)) * η a (R • (y₂ : Amb d)) * H (R • (y₁ : Amb d) - R • (y₂ : Amb d))
      by_cases hdist : 2 * r < ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖
      · have h0 := hH_supp _ hdist
        rw [h0]; simp
      · push Not at hdist
        have hy₁_act : y₁ ∈ E_act := ⟨hy₁, y₂, hy₂, hdist⟩
        have hterm_eq : ∀ a ∈ A_net,
            ζ a (R • (y₁ : Amb d)) * η a (R • (y₂ : Amb d)) * H (R • (y₁ : Amb d) - R • (y₂ : Amb d)) =
            ζ a (R • (y₁ : Amb d)) * H (R • (y₁ : Amb d) - R • (y₂ : Amb d)) := by
          intro a _
          by_cases hza : 2 * r < ‖R • (y₁ : Amb d) - R • (a : Amb d)‖
          · have h0 := hζ_supp a (R • (y₁ : Amb d)) (by rwa [hrR_mul])
            rw [h0]; simp
          · push Not at hza
            have h4r : ‖R • (y₂ : Amb d) - R • (a : Amb d)‖ ≤ 4 * r := by
              have htri := norm_add_le (R • (y₂ : Amb d) - R • (y₁ : Amb d)) (R • (y₁ : Amb d) - R • (a : Amb d))
              rw [sub_add_sub_cancel, norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d))] at htri; linarith
            have hη1 : η a (R • (y₂ : Amb d)) = 1 :=
              stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr h4r)
            rw [hη1, mul_one]
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, hζ_sum y₁ hy₁_act, one_mul]
    rw [ptsEvalOn_congr (g := fun x => ∑ a ∈ A_net, ptsEvalOn d N n₂ pts₂ E₂ (fun y => ζ a x * η a y * H (x - y))) hpt_inner]
    have hint_a : ∀ a ∈ A_net, Integrable (fun y₁ : S d => E₁.indicator (fun x =>
        ptsEvalOn d N n₂ pts₂ E₂ (fun y => ζ a x * η a y * H (x - y))) (R • (y₁ : Amb d))) (sigma d) := by
      intro a ha
      refine integrable_ite_sigma (N := N) hE₁.1 ?_
      -- continuity of `x ↦ ptsEvalOn d N n₂ pts₂ E₂ (fun y => ζ a x * η a y * H (x - y))`
      have hsum_c : Continuous (fun x : Amb d =>
          ∑ j : Fin n₂, E₂.indicator (fun y => ζ a x * η a y * H (x - y)) (R • (pts₂ j : Amb d))) := by
        refine continuous_finsetSum Finset.univ fun j _ => ?_
        by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
        · simp only [Set.indicator_of_mem hj]
          exact (((hζ_cd a).continuous.mul continuous_const).mul
            (hH_cd.continuous.comp (continuous_id.sub continuous_const)))
        · simp only [Set.indicator_of_notMem hj]; exact continuous_const
      have hint_c : Continuous (fun x : Amb d =>
          ∫ y : S d, E₂.indicator (fun z => ζ a x * η a z * H (x - z)) (R • (y : Amb d)) ∂(sigma d)) := by
        -- parametric integral continuity via `contDiffOn_integral_finiteMeasure` at `m = 0`
        set S₂ : Set (S d) := {y : S d | R • (y : Amb d) ∈ E₂}
        have hS₂_m : MeasurableSet S₂ := (continuous_subtype_val.const_smul R).measurable hE₂.1
        have heq_i : (fun x : Amb d => ∫ y : S d, E₂.indicator
              (fun z => ζ a x * η a z * H (x - z)) (R • (y : Amb d)) ∂(sigma d)) =
            fun x : Amb d => ∫ y : S d, ζ a x * η a (R • (y : Amb d)) * H (x - R • (y : Amb d))
              ∂((sigma d).restrict S₂) := by
          ext x; rw [← integral_indicator hS₂_m]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; by_cases hy : R • (y : Amb d) ∈ E₂
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ S₂ from hy)]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ S₂ from hy)]
        rw [heq_i]
        have h0 := (contDiffOn_integral_finiteMeasure (μ := (sigma d).restrict S₂) (s := Set.univ)
          isOpen_univ (m := 0) (f := fun x (y : S d) => ζ a x * η a (R • (y : Amb d)) * H (x - R • (y : Amb d)))
          (M := fun _ => C_pou * M_H)
          (fun y => ((((hζ_cd a).of_le (by simp)).mul contDiff_const).mul
            ((hH_cd.of_le (by exact_mod_cast (Nat.zero_le _))).comp (contDiff_id.sub contDiff_const))).contDiffOn)
          (fun x _ i hi => by
            have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
            subst hi0
            have hcont : Continuous (fun y : S d => iteratedFDeriv ℝ 0
                (fun z => ζ a z * η a (R • (y : Amb d)) * H (z - R • (y : Amb d))) x) := by
              let e0 : ℝ ≃ₗᵢ[ℝ] (ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Amb d) ℝ) :=
                (continuousMultilinearCurryFin0 ℝ (Amb d) ℝ).symm
              have heq_f : (fun y : S d => iteratedFDeriv ℝ 0
                  (fun z => ζ a z * η a (R • (y : Amb d)) * H (z - R • (y : Amb d))) x) =
                  fun y : S d => e0 (ζ a x * η a (R • (y : Amb d)) * H (x - R • (y : Amb d))) := by
                ext y v; simp [e0]
              rw [heq_f]
              exact e0.continuous.comp ((continuous_const.mul
                ((radial_cutoff_contDiff _ _).continuous.comp (continuous_subtype_val.const_smul R))).mul
                (hH_cd.continuous.comp (continuous_const.sub (continuous_subtype_val.const_smul R))))
            exact hcont.aestronglyMeasurable)
          (fun y x _ i hi => by
            have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
            subst hi0
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, abs_mul]
            have h1 : |ζ a x| ≤ C_pou := by
              have := hζ_bd a ha 0 (Nat.zero_le m) x
              simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
            have h2 : |η a (R • (y : Amb d))| ≤ 1 := by
              rw [abs_of_nonneg (stressChi_nonneg _)]; exact stressChi_le_one _
            have h3 : |H (x - R • (y : Amb d))| ≤ M_H := by
              have := hH_bd 0 (Nat.zero_le _) (x - R • (y : Amb d))
              simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
            calc |ζ a x| * |η a (R • (y : Amb d))| * |H (x - R • (y : Amb d))|
                ≤ C_pou * 1 * M_H := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
                  h3 (abs_nonneg _) (by positivity)
              _ = C_pou * M_H := by ring)).1
        exact (contDiffOn_univ.mp h0).continuous
      exact hsum_c.sub (continuous_const.mul hint_c)
    rw [ptsEvalOn_finset_sum A_net _ hint_a]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (ptsDoubleOn_eq_iterated_ptsEvalOn hE₁.1 hE₂.1 (hK_a_cont a)
      (fun x => by rw [sub_self, hH0, mul_zero])).symm
  -- Bound each term `a ∈ A_net` via `ptsDoubleOn_conv_pair_bound` at scale `t = 8 * r`
  have heach : ∀ a ∈ A_net,
      |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun x y => ζ a x * η a y * H (x - y))| ≤
        ((2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
          (M_H * (8 : ℝ) ^ (2 * m))) * (8 * r) ^ (2 * ((d : ℝ) - p)) := by
    intro a ha
    have hRa_norm : ‖R • (a : Amb d)‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
        show ‖(a : Amb d)‖ = 1 by simp, mul_one]
    have hbd := ptsDoubleOn_conv_pair_bound (B₁ := C_pou * (8 ^ m : ℝ))
      (B₂ := C_rad * (2 ^ m : ℝ)) (M_H := M_H * (8 : ℝ) ^ (2 * m))
      hE₁ hE₂ hRa_norm hRa_norm (by linarith : 1 ≤ 8 * r) h8r3R
      (by positivity) (by positivity) (by positivity)
      ((hζ_cd a).of_le (by simp)) ((radial_cutoff_contDiff (R • (a : Amb d)) (4 * r)).of_le (by simp))
      hH_cd hH0
      (fun x hx => hζ_supp a x (by rw [hrR_mul]; linarith))
      (fun y hy => stressChi_zero_of_two_le ((le_div_iff₀ (by positivity)).mpr (by linarith)))
      (fun i hi x => by
        have h1 := hζ_bd a ha i hi x; rw [hrR_mul] at h1
        have h8 : r ^ (-(i : ℝ)) = (8 : ℝ) ^ (i : ℝ) * (8 * r) ^ (-(i : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hr_pos.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), add_neg_cancel, Real.rpow_zero, one_mul]
        have h8i : (8 : ℝ) ^ (i : ℝ) ≤ (8 ^ m : ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hi
        rw [h8] at h1
        exact h1.trans (by
          calc C_pou * ((8 : ℝ) ^ (i : ℝ) * (8 * r) ^ (-(i : ℝ)))
              = (C_pou * (8 : ℝ) ^ (i : ℝ)) * (8 * r) ^ (-(i : ℝ)) := by ring
            _ ≤ (C_pou * (8 ^ m : ℝ)) * (8 * r) ^ (-(i : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8i (by positivity)) (by positivity)))
      (fun j hj y => by
        have h1 := hrad (R • (a : Amb d)) (4 * r) (by positivity) j hj y
        have h2 : (4 * r) ^ (-(j : ℝ)) = (2 : ℝ) ^ (j : ℝ) * (8 * r) ^ (-(j : ℝ)) := by
          calc (4 * r) ^ (-(j : ℝ))
              = (2 : ℝ) ^ (j : ℝ) * ((2 : ℝ) ^ (-(j : ℝ)) * (4 * r) ^ (-(j : ℝ))) := by
                rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul]
            _ = (2 : ℝ) ^ (j : ℝ) * (2 * (4 * r)) ^ (-(j : ℝ)) := by
                rw [← Real.mul_rpow (by norm_num) (by positivity)]
            _ = (2 : ℝ) ^ (j : ℝ) * (8 * r) ^ (-(j : ℝ)) := by congr 2; ring
        have h2j : (2 : ℝ) ^ (j : ℝ) ≤ (2 ^ m : ℝ) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
        rw [h2] at h1
        exact h1.trans (by
          calc C_rad * ((2 : ℝ) ^ (j : ℝ) * (8 * r) ^ (-(j : ℝ)))
              = (C_rad * (2 : ℝ) ^ (j : ℝ)) * (8 * r) ^ (-(j : ℝ)) := by ring
            _ ≤ (C_rad * (2 ^ m : ℝ)) * (8 * r) ^ (-(j : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2j (by positivity)) (by positivity)))
      (fun k hk w => by
        have h1 := hH_bd k hk w
        have h8 : r ^ (-(k : ℝ)) = (8 : ℝ) ^ (k : ℝ) * (8 * r) ^ (-(k : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hr_pos.le, ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), add_neg_cancel, Real.rpow_zero, one_mul]
        have h8k : (8 : ℝ) ^ (k : ℝ) ≤ (8 : ℝ) ^ (2 * m) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hk
        rw [h8] at h1
        exact h1.trans (by
          calc M_H * ((8 : ℝ) ^ (k : ℝ) * (8 * r) ^ (-(k : ℝ)))
              = (M_H * (8 : ℝ) ^ (k : ℝ)) * (8 * r) ^ (-(k : ℝ)) := by ring
            _ ≤ (M_H * (8 : ℝ) ^ (2 * m)) * (8 * r) ^ (-(k : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h8k hM_H) (by positivity)))
    exact hbd
  -- Sum over `a ∈ A_net`
  rw [hdecomp]
  have hcard : (A_net.card : ℝ) ≤ N_net := hnet_bd A_net hA_mem hA_sep
  have h8pow : (8 * r) ^ (2 * ((d : ℝ) - p)) ≤ (8 : ℝ) ^ (2 * (d : ℝ)) * r ^ (2 * ((d : ℝ) - p)) := by
    rw [Real.mul_rpow (by norm_num) hr_pos.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
  have hC1 := hE₁.2.1; have hC2 := hE₂.2.1
  calc |∑ a ∈ A_net, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun x y => ζ a x * η a y * H (x - y))|
      ≤ ∑ a ∈ A_net, |ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun x y => ζ a x * η a y * H (x - y))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ A_net, (((2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
          (M_H * (8 : ℝ) ^ (2 * m))) * (8 * r) ^ (2 * ((d : ℝ) - p))) := Finset.sum_le_sum heach
    _ = (A_net.card : ℝ) * (((2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
          (M_H * (8 : ℝ) ^ (2 * m))) * (8 * r) ^ (2 * ((d : ℝ) - p))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N_net * (((2 ^ m : ℝ) ^ 2 * C₁ * C₂ * (C_pou * (8 ^ m : ℝ)) * (C_rad * (2 ^ m : ℝ)) *
          (M_H * (8 : ℝ) ^ (2 * m))) * ((8 : ℝ) ^ (2 * (d : ℝ)) * r ^ (2 * ((d : ℝ) - p)))) :=
        mul_le_mul hcard (mul_le_mul_of_nonneg_left h8pow (by positivity)) (by positivity) hN_net
    _ = C_sh * C₁ * C₂ * M_H * N_net * r ^ (2 * ((d : ℝ) - p)) := by ring

/-- Linearity of `ptsDoubleOn` under finite decomposition of a kernel. -/
lemma ptsDoubleOn_add {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ : Set (Amb d)} {K₁ K₂ : Amb d → Amb d → ℝ}
    (h1a : ∀ i : Fin n₁, Integrable (fun y : S d => E₂.indicator (K₁ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d))
    (h2a : ∀ i : Fin n₁, Integrable (fun y : S d => E₂.indicator (K₂ ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d))
    (h1b : ∀ j : Fin n₂, Integrable (fun y : S d => E₁.indicator (fun a => K₁ a ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d))
    (h2b : ∀ j : Fin n₂, Integrable (fun y : S d => E₁.indicator (fun a => K₂ a ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d))
    (h1p : Integrable (fun p : S d × S d => E₁.indicator (fun a => E₂.indicator (K₁ a) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d))) ((sigma d).prod (sigma d)))
    (h2p : Integrable (fun p : S d × S d => E₁.indicator (fun a => E₂.indicator (K₂ a) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d))) ((sigma d).prod (sigma d))) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun a b => K₁ a b + K₂ a b) =
      ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K₁ + ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K₂ := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  unfold ptsDoubleOn; dsimp only
  have ht1 : (∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K₁ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) + K₂ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) =
      (∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
        then K₁ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) +
      (∑ i : Fin n₁, ∑ j : Fin n₂,
        if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
        then K₂ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  have ht2 : (∑ i : Fin n₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (fun b => K₁ a b + K₂ a b)
        (R • (y : Amb d)) ∂(sigma d)) (R • (pts₁ i : Amb d))) =
      (∑ i : Fin n₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K₁ a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d))) +
      (∑ i : Fin n₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K₂ a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : R • (pts₁ i : Amb d) ∈ E₁
    · simp only [Set.indicator_of_mem hi]
      have heq : (fun y : S d => E₂.indicator (fun b => K₁ (R • (pts₁ i : Amb d)) b + K₂ (R • (pts₁ i : Amb d)) b)
            (R • (y : Amb d))) =
          fun y : S d => E₂.indicator (K₁ (R • (pts₁ i : Amb d))) (R • (y : Amb d)) +
            E₂.indicator (K₂ (R • (pts₁ i : Amb d))) (R • (y : Amb d)) :=
        funext fun y => congr_fun (Set.indicator_add E₂ _ _) _
      rw [heq, integral_add (h1a i) (h2a i)]
    · simp only [Set.indicator_of_notMem hi, add_zero]
  have ht3 : (∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K₁ a b + K₂ a b)
        (R • (y : Amb d)) ∂(sigma d)) (R • (pts₂ j : Amb d))) =
      (∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K₁ a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d))) +
      (∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K₂ a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
    · simp only [Set.indicator_of_mem hj]
      have heq : (fun y : S d => E₁.indicator (fun a => K₁ a (R • (pts₂ j : Amb d)) + K₂ a (R • (pts₂ j : Amb d)))
            (R • (y : Amb d))) =
          fun y : S d => E₁.indicator (fun a => K₁ a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) +
            E₁.indicator (fun a => K₂ a (R • (pts₂ j : Amb d))) (R • (y : Amb d)) :=
        funext fun y => congr_fun (Set.indicator_add E₁ _ _) _
      rw [heq, integral_add (h1b j) (h2b j)]
    · simp only [Set.indicator_of_notMem hj, add_zero]
  have ht4 : (∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (fun b => K₁ a b + K₂ a b) (R • (y₂ : Amb d)))
          (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      (∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (K₁ a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) +
      (∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (K₂ a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) := by
    have hpt : (fun p : S d × S d =>
          E₁.indicator (fun a => E₂.indicator (fun b => K₁ a b + K₂ a b) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) =
        fun p : S d × S d =>
          E₁.indicator (fun a => E₂.indicator (K₁ a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)) +
          E₁.indicator (fun a => E₂.indicator (K₂ a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)) := by
      ext p
      by_cases h1 : R • (p.1 : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1, Set.indicator_of_mem h1]
        exact congr_fun (Set.indicator_add E₂ _ _) _
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, Set.indicator_of_notMem h1, add_zero]
    have h12p : Integrable (fun p : S d × S d =>
        E₁.indicator (fun a => E₂.indicator (fun b => K₁ a b + K₂ a b) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)))
        ((sigma d).prod (sigma d)) := by rw [hpt]; exact h1p.add h2p
    rw [← integral_prod _ h12p, ← integral_prod _ h1p, ← integral_prod _ h2p,
      hpt, integral_add h1p h2p]
  rw [ht1, ht2, ht3, ht4]; ring

lemma ptsDoubleOn_congr {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ : Set (Amb d)} {K₁ K₂ : Amb d → Amb d → ℝ}
    (h : ∀ y₁ y₂ : S d, let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ));
      R • (y₁ : Amb d) ∈ E₁ → R • (y₂ : Amb d) ∈ E₂ → y₁ ≠ y₂ →
      K₁ (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) = K₂ (R • (y₁ : Amb d)) (R • (y₂ : Amb d)))
    (hd : 2 ≤ d) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K₁ = ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ K₂ := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  have hae_ne : ∀ z : S d, ∀ᵐ y : S d ∂(sigma d), y ≠ z := fun z => by
    have h0 : sigma d {z} = 0 := by
      have heq : ({z} : Set (S d)) = {y : S d | ‖(y : Amb d) - (z : Amb d)‖ = 0} := by
        ext y; simp [sub_eq_zero, Subtype.ext_iff]
      rw [heq]; exact sigma_sphere_shell_eq_zero hd z 0
    exact (ae_iff.mpr (by simpa using h0))
  unfold ptsDoubleOn; dsimp only
  have ht1 : (∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K₁ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0) =
      ∑ i : Fin n₁, ∑ j : Fin n₂,
      if pts₁ i ≠ pts₂ j ∧ R • (pts₁ i : Amb d) ∈ E₁ ∧ R • (pts₂ j : Amb d) ∈ E₂
      then K₂ (R • (pts₁ i : Amb d)) (R • (pts₂ j : Amb d)) else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hc
    · exact h (pts₁ i) (pts₂ j) hc.2.1 hc.2.2 hc.1
    · rfl
  have ht2 : (∑ i : Fin n₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K₁ a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d))) =
      ∑ i : Fin n₁, E₁.indicator (fun a => ∫ y : S d, E₂.indicator (K₂ a) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₁ i : Amb d)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : R • (pts₁ i : Amb d) ∈ E₁
    · simp only [Set.indicator_of_mem hi]
      refine integral_congr_ae ((hae_ne (pts₁ i)).mono fun y hy => ?_)
      dsimp only
      by_cases hy2 : R • (y : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem hy2, Set.indicator_of_mem hy2]; exact h (pts₁ i) y hi hy2 hy.symm
      · rw [Set.indicator_of_notMem hy2, Set.indicator_of_notMem hy2]
    · simp only [Set.indicator_of_notMem hi]
  have ht3 : (∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K₁ a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d))) =
      ∑ j : Fin n₂, E₂.indicator (fun b => ∫ y : S d, E₁.indicator (fun a => K₂ a b) (R • (y : Amb d)) ∂(sigma d))
        (R • (pts₂ j : Amb d)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : R • (pts₂ j : Amb d) ∈ E₂
    · simp only [Set.indicator_of_mem hj]
      refine integral_congr_ae ((hae_ne (pts₂ j)).mono fun y hy => ?_)
      dsimp only
      by_cases hy1 : R • (y : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy1]; exact h y (pts₂ j) hy1 hj hy
      · rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy1]
    · simp only [Set.indicator_of_notMem hj]
  have ht4 : (∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (K₁ a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d)) =
      ∫ y₁ : S d, ∫ y₂ : S d,
        E₁.indicator (fun a => E₂.indicator (K₂ a) (R • (y₂ : Amb d))) (R • (y₁ : Amb d)) ∂(sigma d) ∂(sigma d) := by
    refine integral_congr_ae (Eventually.of_forall fun y₁ => ?_)
    dsimp only
    by_cases hy1 : R • (y₁ : Amb d) ∈ E₁
    · refine integral_congr_ae ((hae_ne y₁).mono fun y₂ hy2 => ?_)
      dsimp only
      rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy1]
      by_cases h2 : R • (y₂ : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem h2, Set.indicator_of_mem h2]; exact h y₁ y₂ hy1 h2 hy2.symm
      · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem h2]
    · refine integral_congr_ae (Eventually.of_forall fun y₂ => ?_)
      dsimp only; rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy1]
  rw [ht1, ht2, ht3, ht4]

lemma integrable_riesz_prod_sigma {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {s : ℝ} (hsd : s < (d : ℝ))
    {E₁ E₂ : Set (Amb d)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {K : Amb d → Amb d → ℝ} (hK_meas : Measurable (Function.uncurry K))
    {M : ℝ} (hM : 0 ≤ M)
    (hK_dom : ∀ a b : Amb d, |K a b| ≤ M * ‖a - b‖ ^ (-s)) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    (∀ a : S d, Integrable (fun y : S d => E₂.indicator (K (R • (a : Amb d))) (R • (y : Amb d))) (sigma d)) ∧
    (∀ b : S d, Integrable (fun y : S d => E₁.indicator (fun x => K x (R • (b : Amb d))) (R • (y : Amb d))) (sigma d)) ∧
    Integrable (fun p : S d × S d =>
      E₁.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)))
      ((sigma d).prod (sigma d)) := by
  intro R
  have hR_pos : 0 < R := scaleR_pos hN
  have hsmul : Continuous (fun y : S d => R • (y : Amb d)) := continuous_subtype_val.const_smul R
  have hdom_pt : ∀ a b : S d, |K (R • (a : Amb d)) (R • (b : Amb d))| ≤
      (M * R ^ (-s)) * ‖(b : Amb d) - (a : Amb d)‖ ^ (-s) := fun a b => by
    refine (hK_dom _ _).trans_eq ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, norm_sub_rev,
      Real.mul_rpow hR_pos.le (norm_nonneg _)]; ring
  have h1 : ∀ a : S d, Integrable (fun y : S d => E₂.indicator (K (R • (a : Amb d))) (R • (y : Amb d))) (sigma d) := by
    intro a
    have hK_a : Measurable (fun y : S d => K (R • (a : Amb d)) (R • (y : Amb d))) :=
      hK_meas.comp (measurable_const.prodMk hsmul.measurable)
    have hfull : Integrable (fun y : S d => K (R • (a : Amb d)) (R • (y : Amb d))) (sigma d) :=
      ((integral_riesz_sigma hd hsd a).1.const_mul (M * R ^ (-s))).mono' hK_a.aestronglyMeasurable
        (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hdom_pt a y)
    have hind : (fun y : S d => E₂.indicator (K (R • (a : Amb d))) (R • (y : Amb d))) =
        {y : S d | R • (y : Amb d) ∈ E₂}.indicator (fun y : S d => K (R • (a : Amb d)) (R • (y : Amb d))) := by
      ext y; by_cases hy : R • (y : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y : S d | R • (y : Amb d) ∈ E₂} from hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ {y : S d | R • (y : Amb d) ∈ E₂} from hy)]
    rw [hind]; exact hfull.indicator (hsmul.measurable hE₂)
  have h2 : ∀ b : S d, Integrable (fun y : S d => E₁.indicator (fun x => K x (R • (b : Amb d))) (R • (y : Amb d))) (sigma d) := by
    intro b
    have hK_b : Measurable (fun y : S d => K (R • (y : Amb d)) (R • (b : Amb d))) :=
      hK_meas.comp (hsmul.measurable.prodMk measurable_const)
    have hfull : Integrable (fun y : S d => K (R • (y : Amb d)) (R • (b : Amb d))) (sigma d) :=
      ((integral_riesz_sigma hd hsd b).1.const_mul (M * R ^ (-s))).mono' hK_b.aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs]; refine (hdom_pt y b).trans_eq ?_; rw [norm_sub_rev])
    have hind : (fun y : S d => E₁.indicator (fun x => K x (R • (b : Amb d))) (R • (y : Amb d))) =
        {y : S d | R • (y : Amb d) ∈ E₁}.indicator (fun y : S d => K (R • (y : Amb d)) (R • (b : Amb d))) := by
      ext y; by_cases hy : R • (y : Amb d) ∈ E₁
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ {y : S d | R • (y : Amb d) ∈ E₁} from hy)]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ {y : S d | R • (y : Amb d) ∈ E₁} from hy)]
    rw [hind]; exact hfull.indicator (hsmul.measurable hE₁)
  have h3 : Integrable (fun p : S d × S d =>
      E₁.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)))
      ((sigma d).prod (sigma d)) := by
    have hsm1 : Continuous (fun p : S d × S d => R • (p.1 : Amb d)) := hsmul.comp continuous_fst
    have hsm2 : Continuous (fun p : S d × S d => R • (p.2 : Amb d)) := hsmul.comp continuous_snd
    have hmeas_p : MeasurableSet {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} :=
      (hsm1.measurable hE₁).inter (hsm2.measurable hE₂)
    have hK_p : Measurable (fun p : S d × S d => K (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) :=
      hK_meas.comp (hsm1.measurable.prodMk hsm2.measurable)
    have hdom_int : Integrable (fun p : S d × S d =>
        (M * R ^ (-s)) * ‖(p.2 : Amb d) - (p.1 : Amb d)‖ ^ (-s)) ((sigma d).prod (sigma d)) := by
      rw [integrable_prod_iff]
      · refine ⟨Eventually.of_forall fun a => (integral_riesz_sigma hd hsd a).1.const_mul _, ?_⟩
        have hconst : (fun a : S d => ∫ b : S d, ‖(M * R ^ (-s)) * ‖(b : Amb d) - (a : Amb d)‖ ^ (-s)‖ ∂(sigma d)) =
            fun _ => (M * R ^ (-s)) * uniformPotential d s := by
          ext a
          have hnn : ∀ b : S d, ‖(M * R ^ (-s)) * ‖(b : Amb d) - (a : Amb d)‖ ^ (-s)‖ =
              (M * R ^ (-s)) * ‖(b : Amb d) - (a : Amb d)‖ ^ (-s) := fun b =>
            Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
          simp_rw [hnn]
          rw [integral_const_mul, (integral_riesz_sigma hd hsd a).2]
        rw [hconst]; exact integrable_const _
      · exact ((continuous_norm.comp ((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_fst))).measurable.pow_const (-s)).const_mul
          (M * R ^ (-s)) |>.aestronglyMeasurable
    have hfull : Integrable (fun p : S d × S d => K (R • (p.1 : Amb d)) (R • (p.2 : Amb d)))
        ((sigma d).prod (sigma d)) :=
      hdom_int.mono' hK_p.aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hdom_pt p.1 p.2)
    have hind : (fun p : S d × S d =>
          E₁.indicator (fun a => E₂.indicator (K a) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) =
        {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂}.indicator
          (fun p : S d × S d => K (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) := by
      ext p
      by_cases h1p : R • (p.1 : Amb d) ∈ E₁
      · by_cases h2p : R • (p.2 : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem h1p, Set.indicator_of_mem h2p,
            Set.indicator_of_mem (show p ∈ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from ⟨h1p, h2p⟩)]
        · rw [Set.indicator_of_mem h1p, Set.indicator_of_notMem h2p,
            Set.indicator_of_notMem (show p ∉ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from fun h => h2p h.2)]
      · rw [Set.indicator_of_notMem h1p,
          Set.indicator_of_notMem (show p ∉ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from fun h => h1p h.1)]
    rw [hind]; exact hfull.indicator hmeas_p
  exact ⟨h1, h2, h3⟩

lemma ptsDoubleOn_finset_sum_cont {ι : Type*} {d N n₁ n₂ : ℕ} {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
    {E₁ E₂ : Set (Amb d)} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (s : Finset ι) (K : ι → Amb d → Amb d → ℝ)
    (hK : ∀ a ∈ s, Continuous (Function.uncurry (K a))) :
    ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (fun x y => ∑ a ∈ s, K a x y) =
      ∑ a ∈ s, ptsDoubleOn d N n₁ n₂ pts₁ pts₂ E₁ E₂ (K a) := by
  classical
  have hint_c : ∀ {G : Amb d → Amb d → ℝ}, Continuous (Function.uncurry G) →
      (∀ i : Fin n₁, Integrable (fun y : S d => E₂.indicator (G ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d)))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d)) ∧
      (∀ j : Fin n₂, Integrable (fun y : S d => E₁.indicator (fun x => G x ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d)))
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d))) (sigma d)) ∧
      Integrable (fun p : S d × S d => E₁.indicator (fun x => E₂.indicator (G x)
        ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 : Amb d))) ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.1 : Amb d)))
        ((sigma d).prod (sigma d)) := by
    intro G hG
    set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    have hsm : Continuous (fun y : S d => R • (y : Amb d)) := continuous_subtype_val.const_smul R
    refine ⟨fun i => integrable_ite_sigma (N := N) hE₂ (hG.comp (continuous_const.prodMk continuous_id)),
      fun j => integrable_ite_sigma (N := N) hE₁ (hG.comp (continuous_id.prodMk continuous_const)), ?_⟩
    have hsm1 : Continuous (fun p : S d × S d => R • (p.1 : Amb d)) := hsm.comp continuous_fst
    have hsm2 : Continuous (fun p : S d × S d => R • (p.2 : Amb d)) := hsm.comp continuous_snd
    have hmeas_p : MeasurableSet {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} :=
      (hsm1.measurable hE₁).inter (hsm2.measurable hE₂)
    have hind : (fun p : S d × S d => E₁.indicator (fun x => E₂.indicator (G x) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) =
        {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂}.indicator
          (fun p : S d × S d => G (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) := by
      ext p
      by_cases h1 : R • (p.1 : Amb d) ∈ E₁
      · by_cases h2 : R • (p.2 : Amb d) ∈ E₂
        · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            Set.indicator_of_mem (show p ∈ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from ⟨h1, h2⟩)]
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem (show p ∉ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from fun h => h2 h.2)]
      · rw [Set.indicator_of_notMem h1,
          Set.indicator_of_notMem (show p ∉ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from fun h => h1 h.1)]
    rw [hind]
    exact ((hG.comp (hsm1.prodMk hsm2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hmeas_p
  induction s using Finset.induction_on with
  | empty => simp [ptsDoubleOn]
  | insert a s ha ih =>
    have hKa := hK a (Finset.mem_insert_self a s)
    have hKs : Continuous (Function.uncurry fun x y => ∑ b ∈ s, K b x y) := by
      have heq : (Function.uncurry fun x y => ∑ b ∈ s, K b x y) = fun p => ∑ b ∈ s, Function.uncurry (K b) p := by
        ext p; rfl
      rw [heq]; exact continuous_finsetSum s fun b hb => hK b (Finset.mem_insert_of_mem hb)
    have hfun : (fun x y => ∑ b ∈ insert a s, K b x y) = fun x y => K a x y + ∑ b ∈ s, K b x y := by
      ext x y; exact Finset.sum_insert ha
    have ha_i := hint_c hKa
    have hs_i := hint_c hKs
    rw [hfun, ptsDoubleOn_add ha_i.1 hs_i.1 ha_i.2.1 hs_i.2.1 ha_i.2.2 hs_i.2.2,
      Finset.sum_insert ha, ih fun b hb => hK b (Finset.mem_insert_of_mem hb)]

lemma integrable_cont_prod_sigma {d N : ℕ} {E₁ E₂ : Set (Amb d)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {K : Amb d → Amb d → ℝ} (hK : Continuous (Function.uncurry K)) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    (∀ a : S d, Integrable (fun y : S d => E₂.indicator (K (R • (a : Amb d))) (R • (y : Amb d))) (sigma d)) ∧
    (∀ b : S d, Integrable (fun y : S d => E₁.indicator (fun x => K x (R • (b : Amb d))) (R • (y : Amb d))) (sigma d)) ∧
    Integrable (fun p : S d × S d =>
      E₁.indicator (fun x => E₂.indicator (K x) (R • (p.2 : Amb d))) (R • (p.1 : Amb d)))
      ((sigma d).prod (sigma d)) := by
  intro R
  have hsm : Continuous (fun y : S d => R • (y : Amb d)) := continuous_subtype_val.const_smul R
  refine ⟨fun a => integrable_ite_sigma (N := N) hE₂ (hK.comp (continuous_const.prodMk continuous_id)),
    fun b => integrable_ite_sigma (N := N) hE₁ (hK.comp (continuous_id.prodMk continuous_const)), ?_⟩
  have hsm1 : Continuous (fun p : S d × S d => R • (p.1 : Amb d)) := hsm.comp continuous_fst
  have hsm2 : Continuous (fun p : S d × S d => R • (p.2 : Amb d)) := hsm.comp continuous_snd
  have hmeas_p : MeasurableSet {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} :=
    (hsm1.measurable hE₁).inter (hsm2.measurable hE₂)
  have hind : (fun p : S d × S d => E₁.indicator (fun x => E₂.indicator (K x) (R • (p.2 : Amb d))) (R • (p.1 : Amb d))) =
      {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂}.indicator
        (fun p : S d × S d => K (R • (p.1 : Amb d)) (R • (p.2 : Amb d))) := by
    ext p
    by_cases h1 : R • (p.1 : Amb d) ∈ E₁
    · by_cases h2 : R • (p.2 : Amb d) ∈ E₂
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
          Set.indicator_of_mem (show p ∈ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from ⟨h1, h2⟩)]
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_notMem (show p ∉ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from fun h => h2 h.2)]
    · rw [Set.indicator_of_notMem h1,
        Set.indicator_of_notMem (show p ∉ {p : S d × S d | R • (p.1 : Amb d) ∈ E₁ ∧ R • (p.2 : Amb d) ∈ E₂} from fun h => h1 h.1)]
  rw [hind]
  exact ((hK.comp (hsm1.prodMk hsm2)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).indicator hmeas_p

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
