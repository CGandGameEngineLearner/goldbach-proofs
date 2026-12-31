import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4aEqualAreaAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore

open scoped InnerProductSpace Topology ContDiff BigOperators NNReal ENNReal Classical
open MeasureTheory Set Filter
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothCutoffs
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bSmoothTools

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy

/-! ## Section 4: Equal-Area Balls, Ellipsoid Cuts, and Clipped Smooth Count (§S3) -/

noncomputable def eaBall (d : ℕ) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (R W : ℝ) : Set (Amb d) :=
  Part4aEqualAreaAndDiv.eaChart d z U R '' Metric.closedBall (0 : Ed d) W

noncomputable def ellipsoidCut (d : ℕ) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (R W : ℝ)
    (K : ℕ) (A : Fin K → (Ed d ≃L[ℝ] Ed d)) : Set (Amb d) :=
  Part4aEqualAreaAndDiv.eaChart d z U R '' {u : Ed d | ‖u‖ ≤ W ∧ ∀ k : Fin K, ‖A k u‖ ≤ W}

lemma eaBall_eq_ellipsoidCut_zero (d : ℕ) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d) (R W : ℝ) :
    eaBall d z U R W = ellipsoidCut d z U R W 0 Fin.elim0 := by
  ext y; simp [eaBall, ellipsoidCut, Metric.mem_closedBall, dist_zero_right]

lemma measurableSet_ellipsoidCut {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R W : ℝ} (hR : 0 < R)
    (hW : W ≤ Part4aEqualAreaAndDiv.c_ea d * R) (K : ℕ) (A : Fin K → (Ed d ≃L[ℝ] Ed d)) :
    MeasurableSet (ellipsoidCut d z U R W K A) := by
  set Q : Set (Ed d) := {u : Ed d | ‖u‖ ≤ W ∧ ∀ k : Fin K, ‖A k u‖ ≤ W}
  have hQ_closed : IsClosed Q := by
    have h1 : IsClosed {u : Ed d | ‖u‖ ≤ W} := isClosed_le continuous_norm continuous_const
    have h2 : IsClosed {u : Ed d | ∀ k : Fin K, ‖A k u‖ ≤ W} := by
      have : {u : Ed d | ∀ k : Fin K, ‖A k u‖ ≤ W} = ⋂ k : Fin K, {u : Ed d | ‖A k u‖ ≤ W} := by
        ext u; simp
      rw [this]
      exact isClosed_iInter fun k => isClosed_le ((A k).continuous.norm) continuous_const
    exact h1.inter h2
  have hQ_sub : Q ⊆ Metric.closedBall (0 : Ed d) W := fun u hu => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
  have hQ_cpt : IsCompact Q := (isCompact_closedBall (0 : Ed d) W).of_isClosed_subset hQ_closed hQ_sub
  have hcont : ContinuousOn (Part4aEqualAreaAndDiv.eaChart d z U R) Q := by
    intro u hu
    have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact le_trans hu.1 hW
    obtain ⟨_, _, hcd⟩ := Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd 0
    exact (hcd hz hUz hR hu_cb).1.continuousAt.continuousWithinAt
  exact (hQ_cpt.image_of_continuousOn hcont).isClosed.measurableSet

lemma ellipsoidCut_subset_ball {d : ℕ} (hd : 2 ≤ d) {z : Amb d} (hz : ‖z‖ = 1)
    {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0) {R W : ℝ} (hR : 0 < R) (_hW0 : 0 ≤ W)
    (hW : W ≤ Part4aEqualAreaAndDiv.c_ea d * R) (K : ℕ) (A : Fin K → (Ed d ≃L[ℝ] Ed d))
    {y : Amb d} (hy : y ∈ ellipsoidCut d z U R W K A) :
    ‖y - R • z‖ ≤ 2 * W := by
  obtain ⟨u, hu, rfl⟩ := hy
  have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
    simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans hu.1 hW
  have h0_cb : (0 : Ed d) ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
    Metric.mem_closedBall_self (by have := Part4aEqualAreaAndDiv.c_ea_pos d hd; positivity)
  have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR hu_cb h0_cb).2
  rw [Part4aEqualAreaAndDiv.eaChart_zero d hd z U R, sub_zero] at hbil
  linarith [hu.1]

lemma eaChart_N_sigma_integral {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {f : Amb d → ℝ}
    (hf : ∀ x : Amb d, x ∉ Part4aEqualAreaAndDiv.eaChart d z U ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ''
      Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) → f x = 0) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    (N : ℝ) * ∫ y : S d, f (R • (y : Amb d)) ∂(sigma d) =
      (sphereArea d)⁻¹ * ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
        f (Part4aEqualAreaAndDiv.eaChart d z U R u) := by
  intro R
  have hR : 0 < R := scaleR_pos hN
  have hRd : R ^ d = (N : ℝ) := scaleR_pow_d (by omega) hN
  rw [integral_sigma, smul_eq_mul]
  have h1 := Part4aEqualAreaAndDiv.eaChart_toSphere_integral_of_support d hd hz hUz hR hf
  change (N : ℝ) * ((sphereArea d)⁻¹ * ∫ y : S d, f (R • (y : Amb d)) ∂(volume : Measure (Amb d)).toSphere) = _
  rw [← mul_assoc, mul_comm (N : ℝ) (sphereArea d)⁻¹, mul_assoc, ← hRd, h1]

lemma measurePreserving_cle_of_det_one {d : ℕ} (A : Ed d ≃L[ℝ] Ed d)
    (hdet : |LinearMap.det A.toLinearMap| = 1) :
    MeasurePreserving A.toHomeomorph.toMeasurableEquiv (volume : Measure (Ed d)) volume := by
  refine ⟨A.toHomeomorph.toMeasurableEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply A.toHomeomorph.toMeasurableEquiv.measurable hs]
  change volume (A ⁻¹' s) = volume s
  rw [Measure.addHaar_preimage_continuousLinearEquiv]
  have hdet_mul : LinearMap.det A.toLinearMap * LinearMap.det A.symm.toLinearMap = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.det_id]
  have hdet_symm : |LinearMap.det A.symm.toLinearMap| = 1 := by
    have h1 : |LinearMap.det A.toLinearMap| * |LinearMap.det A.symm.toLinearMap| = 1 := by
      rw [← abs_mul, hdet_mul, abs_one]
    rw [hdet, one_mul] at h1; exact h1
  rw [hdet_symm, ENNReal.ofReal_one, one_mul]

lemma sum_indicator_eq_sum_subtype {α : Type*} [Fintype α] {d : ℕ} (S : Set (Amb d))
    (g : α → Amb d) (ψ : Amb d → ℝ) :
    (∑ i : α, S.indicator ψ (g i)) = ∑ i : {i : α // g i ∈ S}, ψ (g i.1) := by
  have h1 : (∑ i : α, S.indicator ψ (g i)) =
      ∑ i ∈ Finset.univ.filter (fun i : α => g i ∈ S), S.indicator ψ (g i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : g i ∈ S
    · simp only [hi, ite_true]
    · simp only [hi, ite_false, Set.indicator_of_notMem hi]
  rw [h1, Finset.sum_congr rfl fun i hi => Set.indicator_of_mem (Finset.mem_filter.mp hi).2 ψ]
  exact Finset.sum_subtype (Finset.univ.filter (fun i : α => g i ∈ S))
    (p := fun i => g i ∈ S) (fun i => by simp) (fun i => ψ (g i))

lemma norm_iteratedFDeriv_mul_rescaled_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {s : Set E} (hs : IsOpen s) {m : ℕ} {t Bf Bg : ℝ}
    (ht : 0 < t) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ContDiffOn ℝ (m : ℕ) f s) (hg : ContDiffOn ℝ (m : ℕ) g s)
    {x : E} (hx : x ∈ s)
    (hfb : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f x‖ ≤ Bf * t ^ (-(j : ℝ)))
    (hgb : ∀ j ≤ m, ‖iteratedFDeriv ℝ j g x‖ ≤ Bg * t ^ (-(j : ℝ)))
    {j : ℕ} (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun y => f y * g y) x‖ ≤
      ((2 ^ m : ℝ) * Bf * Bg) * t ^ (-(j : ℝ)) := by
  have hle := norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hx (n := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j hs hx] at hle
  refine hle.trans ?_
  calc ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f s x‖ * ‖iteratedFDerivWithin ℝ (j - i) g s x‖
      ≤ ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * (Bf * t ^ (-(i : ℝ))) * (Bg * t ^ (-((j - i : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [iteratedFDerivWithin_of_isOpen i hs hx, iteratedFDerivWithin_of_isOpen (j - i) hs hx]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (hfb i (by omega)) (Nat.cast_nonneg _))
            (hgb (j - i) (by omega)) (norm_nonneg _) (by positivity)
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (Bf * Bg * t ^ (-(j : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : t ^ (-(i : ℝ)) * t ^ (-((j - i : ℕ) : ℝ)) = t ^ (-(j : ℝ)) := by
            rw [← Real.rpow_add ht]; congr 1; rw [Nat.cast_sub hi']; ring
          calc (j.choose i : ℝ) * (Bf * t ^ (-(i : ℝ))) * (Bg * t ^ (-((j - i : ℕ) : ℝ)))
              = (j.choose i : ℝ) * (Bf * Bg * (t ^ (-(i : ℝ)) * t ^ (-((j - i : ℕ) : ℝ)))) := by ring
            _ = (j.choose i : ℝ) * (Bf * Bg * t ^ (-(j : ℝ))) := by rw [hpow]
    _ = (2 ^ j : ℝ) * (Bf * Bg * t ^ (-(j : ℝ))) := by
          rw [show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 ^ j : ℝ) by
            exact_mod_cast Nat.sum_range_choose j]
    _ ≤ (2 ^ m : ℝ) * (Bf * Bg * t ^ (-(j : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = ((2 ^ m : ℝ) * Bf * Bg) * t ^ (-(j : ℝ)) := by ring

lemma finset_prod_iteratedFDeriv_rescaled {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → E → ℝ} {m : ℕ} {t B : ℝ} (ht : 0 < t) (hB : 1 ≤ B)
    (hf : ∀ k ∈ s, ContDiff ℝ (m : ℕ) (f k))
    (hfb : ∀ k ∈ s, ∀ j ≤ m, ∀ x : E, ‖iteratedFDeriv ℝ j (f k) x‖ ≤ B * t ^ (-(j : ℝ))) :
    ContDiff ℝ (m : ℕ) (fun x => ∏ k ∈ s, f k x) ∧
    ∀ j ≤ m, ∀ x : E,
      ‖iteratedFDeriv ℝ j (fun y => ∏ k ∈ s, f k y) x‖ ≤
        ((2 ^ m : ℝ) * B) ^ s.card * t ^ (-(j : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp [contDiff_const], fun j _ x => ?_⟩
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, one_mul]
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ j' =>
      rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]
      positivity
  | insert a s ha ih =>
    have hfa : ContDiff ℝ (m : ℕ) (f a) := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      (fun k hk => hfb k (Finset.mem_insert_of_mem hk))
    have hfun : (fun x => ∏ k ∈ insert a s, f k x) = fun x => f a x * ∏ k ∈ s, f k x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun, Finset.card_insert_of_notMem ha]
    refine ⟨hfa.mul hfs.1, fun j hj x => ?_⟩
    have hmul := norm_iteratedFDeriv_mul_rescaled ht (by linarith) (by positivity) hfa hfs.1
      (hfb a (Finset.mem_insert_self a s)) hfs.2 hj x
    refine hmul.trans_eq ?_
    rw [pow_succ]; ring

/-- Globally smooth cutoff-localized ellipsoid step function with scale-`r` derivatives. -/
noncomputable def ellipsoidStepGlob (d : ℕ) (z : Amb d) (U : Ed d →ₗᵢ[ℝ] Amb d)
    (R W r : ℝ) (A : Ed d ≃L[ℝ] Ed d) (y : Amb d) : ℝ :=
  if ‖y - R • z‖ < 24 * W then
    stressChi (‖y - R • z‖ / (11 * W)) *
      smoothStepNeg ((‖A (Part4aEqualAreaAndDiv.eaChartInv d z U R y)‖ ^ 2 - W ^ 2) / (W * r))
  else 0

lemma ellipsoidStepGlob_bounds {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ∃ C_st : ℝ, 1 ≤ C_st ∧
      ∀ {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {R W r : ℝ} (_ : 0 < R) (_ : 1 ≤ W) (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * R)
        (_ : 1 ≤ r) (_ : r ≤ 8 * W)
        (A : Ed d ≃L[ℝ] Ed d) (_ : ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A u‖ ∧ ‖A u‖ ≤ 2 * ‖u‖),
        ContDiff ℝ ∞ (ellipsoidStepGlob d z U R W r A) ∧
        (∀ y : Amb d, 0 ≤ ellipsoidStepGlob d z U R W r A y ∧
          ellipsoidStepGlob d z U R W r A y ≤ 1) ∧
        (∀ y : Amb d, ‖y - R • z‖ ≤ 11 * W →
          ellipsoidStepGlob d z U R W r A y =
            smoothStepNeg ((‖A (Part4aEqualAreaAndDiv.eaChartInv d z U R y)‖ ^ 2 - W ^ 2) / (W * r))) ∧
        (∀ j ≤ m, ∀ y : Amb d,
          ‖iteratedFDeriv ℝ j (ellipsoidStepGlob d z U R W r A) y‖ ≤ C_st * r ^ (-(j : ℝ))) := by
  obtain ⟨C_inv, hC_inv, hinv_cd⟩ := Part4aEqualAreaAndDiv.eaChartInv_contDiff_bounds d hd (max 1 m)
  obtain ⟨M_st, hM_st, hst_bd⟩ := smoothStepNeg_iteratedFDeriv_bound m
  obtain ⟨C_rad, hC_rad, hrad_bd⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m
  set D_inv : ℝ := max 1 C_inv
  set C_q : ℝ := max 1 (4 * (48 * D_inv) ^ 2 + 192 * D_inv + 8)
  set C_comp : ℝ := (m.factorial : ℝ) * C_q * (2 * D_inv) ^ m * (8 : ℝ) ^ m
  set C_loc : ℝ := (m.factorial : ℝ) * M_st * (max 1 C_comp) ^ m
  set C_st : ℝ := (2 ^ m : ℝ) * C_rad * C_loc
  have hD_ge : 1 ≤ D_inv := le_max_left _ _
  have hCq_ge : 1 ≤ C_q := le_max_left _ _
  have hCloc_ge : 1 ≤ C_loc :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos m) hM_st)
      (one_le_pow₀ (le_max_left 1 C_comp))
  have hCst_ge : 1 ≤ C_st :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_two_pow) hC_rad) hCloc_ge
  refine ⟨C_st, hCst_ge, fun {z} hz {U} hUz {R W r} hR hW1 hWR hr1 hrW A hAbil => ?_⟩
  have hW_pos : 0 < W := by linarith
  have hr_pos : 0 < r := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hc'_le : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have hW_le_R : W ≤ R := by nlinarith
  let F : Amb d → ℝ := fun y =>
    smoothStepNeg ((‖A (Part4aEqualAreaAndDiv.eaChartInv d z U R y)‖ ^ 2 - W ^ 2) / (W * r))
  let χ : Amb d → ℝ := fun y => stressChi (‖y - R • z‖ / (11 * W))
  let G : Amb d → ℝ := ellipsoidStepGlob d z U R W r A
  have hinv_on : ContDiffOn ℝ ∞ (Part4aEqualAreaAndDiv.eaChartInv d z U R)
      (Metric.ball (R • z) (24 * W)) := by
    intro y hy
    have hle : ‖y - R • z‖ ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
      have hy' : ‖y - R • z‖ < 24 * W := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      linarith
    exact (hinv_cd hz hUz hR hle).1.contDiffWithinAt
  let g_quad : Ed d → ℝ := fun v => (‖v - 0‖ ^ 2 - W ^ 2) / W ^ 2
  have hgq_cd : ContDiff ℝ ∞ g_quad :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const (W ^ 2)
  let hAinv : Amb d → Ed d := fun y => A (Part4aEqualAreaAndDiv.eaChartInv d z U R y)
  have hhAinv_on : ContDiffOn ℝ ∞ hAinv (Metric.ball (R • z) (24 * W)) :=
    A.toContinuousLinearMap.contDiff.comp_contDiffOn hinv_on
  let fFun : Amb d → ℝ := fun y => (W / r) * g_quad (hAinv y)
  have hF_eq : F = smoothStepNeg ∘ fFun := by
    ext y; dsimp only [F, fFun, g_quad, hAinv, Function.comp_apply]
    simp only [sub_zero]; congr 1; field_simp [hW_pos.ne', hr_pos.ne']
  have hF_on : ContDiffOn ℝ ∞ F (Metric.ball (R • z) (24 * W)) := by
    rw [hF_eq]
    exact smoothStepNeg_contDiff.comp_contDiffOn (contDiffOn_const.mul (hgq_cd.comp_contDiffOn hhAinv_on))
  have hχ_cd : ContDiff ℝ ∞ χ := radial_cutoff_contDiff (R • z) (11 * W)
  have hG_eq_on : Set.EqOn G (fun y => χ y * F y) (Metric.ball (R • z) (24 * W)) := by
    intro y hy
    have hy' : ‖y - R • z‖ < 24 * W := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    simp only [G, ellipsoidStepGlob, hy', ite_true, χ, F]
  have hG_zero_out : ∀ y : Amb d, 22 * W < ‖y - R • z‖ → G y = 0 := by
    intro y hy
    dsimp only [G, ellipsoidStepGlob]
    split_ifs
    · have h2 : 2 ≤ ‖y - R • z‖ / (11 * W) := by
        rw [le_div_iff₀ (by positivity : 0 < 11 * W)]; linarith
      rw [stressChi_zero_of_two_le h2, zero_mul]
    · rfl
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : ‖y - R • z‖ < 24 * W
    · have hmem : y ∈ Metric.ball (R • z) (24 * W) := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have hev : G =ᶠ[𝓝 y] fun x => χ x * F x :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hmem) hG_eq_on
      exact ((hχ_cd.contDiffOn.mul hF_on).contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).congr_of_eventuallyEq hev
    · have hy22 : 22 * W < ‖y - R • z‖ := by linarith
      have hopen : IsOpen {x : Amb d | 22 * W < ‖x - R • z‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have hev : G =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hy22) (fun x hx => hG_zero_out x hx)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hG_01 : ∀ y : Amb d, 0 ≤ G y ∧ G y ≤ 1 := fun y => by
    dsimp only [G, ellipsoidStepGlob]
    split_ifs
    · exact ⟨mul_nonneg (stressChi_nonneg _) (smoothStepNeg_nonneg _),
        (mul_le_mul (stressChi_le_one _) (smoothStepNeg_le_one _) (smoothStepNeg_nonneg _) zero_le_one).trans_eq (mul_one 1)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hG_eq11 : ∀ y : Amb d, ‖y - R • z‖ ≤ 11 * W → G y = F y := fun y hy => by
    have hy24 : ‖y - R • z‖ < 24 * W := by linarith
    have h1 : ‖y - R • z‖ / (11 * W) ≤ 1 := (div_le_one (by positivity)).mpr hy
    simp only [G, ellipsoidStepGlob, hy24, ite_true, F]
    rw [stressChi_one_of_Icc (by positivity) h1, one_mul]
  refine ⟨hG_cd, hG_01, hG_eq11, fun j hj y => ?_⟩
  by_cases hy22 : 22 * W < ‖y - R • z‖
  · have hopen : IsOpen {x : Amb d | 22 * W < ‖x - R • z‖} :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    have hev : Filter.EventuallyEq (𝓝 y) G (fun _ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hy22) (fun x hx => hG_zero_out x hx)
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    cases j with
    | zero => simp; positivity
    | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
  · push Not at hy22
    have hy_ball : y ∈ Metric.ball (R • z) (24 * W) := by
      simp only [Metric.mem_ball, dist_eq_norm]; linarith
    have hev : Filter.EventuallyEq (𝓝 y) G (fun x => χ x * F x) :=
      Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy_ball) hG_eq_on
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
    have hχ_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i χ y‖ ≤ C_rad * r ^ (-(i : ℝ)) := fun i hi => by
      have h1 := hrad_bd (R • z) (11 * W) (by positivity) i hi y
      refine h1.trans ?_
      have hpow : (11 * W) ^ (-(i : ℝ)) ≤ r ^ (-(i : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hr_pos (by linarith) (by simp)
      exact mul_le_mul_of_nonneg_left hpow (by linarith)
    have hF_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i F y‖ ≤ C_loc * r ^ (-(i : ℝ)) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero,
          Real.rpow_zero, mul_one, abs_of_nonneg (smoothStepNeg_nonneg _)]
        exact (smoothStepNeg_le_one _).trans hCloc_ge
      · have hAnorm : ‖A.toContinuousLinearMap‖ ≤ 2 :=
          ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => (hAbil v).2
        have h0 : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • z) = 0 := by
          have h0_cb : (0 : Ed d) ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
            Metric.mem_closedBall_self (by have := Part4aEqualAreaAndDiv.c_ea_pos d hd; positivity)
          rw [← Part4aEqualAreaAndDiv.eaChart_zero d hd z U R]
          exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR h0_cb
        have hu_norm : ‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖ ≤ 24 * D_inv * W := by
          have hcb := (convex_closedBall (R • z) (22 * W)).norm_image_sub_le_of_norm_fderiv_le
            (f := Part4aEqualAreaAndDiv.eaChartInv d z U R) (C := D_inv)
            (fun x hx => by
              have hx' : ‖x - R • z‖ ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
                have hx22 : ‖x - R • z‖ ≤ 22 * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
                linarith
              exact (hinv_cd hz hUz hR hx').1.differentiableAt (by simp))
            (fun x hx => by
              have hx' : ‖x - R • z‖ ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
                have hx22 : ‖x - R • z‖ ≤ 22 * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
                linarith
              rw [← norm_iteratedFDeriv_one]
              have h1 := (hinv_cd hz hUz hR hx').2 1 le_rfl (le_max_left 1 m)
              rw [Nat.cast_one, sub_self, Real.rpow_zero, mul_one] at h1
              exact h1.trans (le_max_right 1 C_inv))
            (Metric.mem_closedBall_self (by positivity))
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy22)
          rw [h0, sub_zero] at hcb
          calc ‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖
              ≤ D_inv * ‖y - R • z‖ := hcb
            _ ≤ D_inv * (22 * W) := mul_le_mul_of_nonneg_left hy22 (by positivity)
            _ ≤ 24 * D_inv * W := by nlinarith
        have hAu_norm : ‖hAinv y‖ ≤ 48 * D_inv * W := by
          calc ‖hAinv y‖ ≤ 2 * ‖Part4aEqualAreaAndDiv.eaChartInv d z U R y‖ := (hAbil _).2
            _ ≤ 2 * (24 * D_inv * W) := by linarith
            _ = 48 * D_inv * W := by ring
        have hgq_bd : ∀ k ≤ i, ‖iteratedFDeriv ℝ k g_quad (hAinv y)‖ ≤ C_q * W ^ (-(k : ℝ)) := by
          intro k hk
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
            dsimp only [g_quad]; rw [sub_zero, abs_div, abs_of_pos (sq_pos_of_pos hW_pos)]
            have hnum : |‖hAinv y‖ ^ 2 - W ^ 2| ≤ ‖hAinv y‖ ^ 2 + W ^ 2 := by
              have h1 := abs_sub (‖hAinv y‖ ^ 2) (W ^ 2)
              rwa [abs_of_nonneg (sq_nonneg ‖hAinv y‖), abs_of_nonneg (sq_nonneg W)] at h1
            have hsq : ‖hAinv y‖ ^ 2 ≤ (48 * D_inv) ^ 2 * W ^ 2 := by
              calc ‖hAinv y‖ ^ 2 ≤ (48 * D_inv * W) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hAu_norm 2
                _ = (48 * D_inv) ^ 2 * W ^ 2 := by ring
            have hdiv : (‖hAinv y‖ ^ 2 + W ^ 2) / W ^ 2 ≤ (48 * D_inv) ^ 2 + 1 := by
              rw [div_le_iff₀ (sq_pos_of_pos hW_pos)]; nlinarith
            have hCq_big : (48 * D_inv) ^ 2 + 1 ≤ C_q := by
              have h1 : 4 * (48 * D_inv) ^ 2 + 192 * D_inv + 8 ≤ C_q := le_max_right _ _
              nlinarith [sq_nonneg (48 * D_inv)]
            exact (div_le_div_of_nonneg_right hnum (sq_nonneg W)).trans (hdiv.trans hCq_big)
          · have hsub_eq : iteratedFDeriv ℝ k g_quad (hAinv y) =
                (W ^ 2)⁻¹ • iteratedFDeriv ℝ k (fun v : Ed d => ‖v - 0‖ ^ 2) (hAinv y) := by
              have h1 : g_quad = fun v => (W ^ 2)⁻¹ • (‖v - 0‖ ^ 2 - W ^ 2) := by
                ext v; simp [g_quad, div_eq_inv_mul]
              have hcd_sq : ContDiff ℝ ∞ (fun v : Ed d => ‖v - 0‖ ^ 2) :=
                (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
              have hcd_sub : ContDiff ℝ ∞ (fun v : Ed d => ‖v - 0‖ ^ 2 - W ^ 2) :=
                hcd_sq.sub contDiff_const
              rw [h1, iteratedFDeriv_const_smul_apply' (a := (W ^ 2)⁻¹)
                (hcd_sub.contDiffAt.of_le (by simp))]
              congr 1
              have hsub := congr_fun (iteratedFDeriv_sub (i := k)
                (hcd_sq.of_le (by simp))
                (contDiff_const (c := W ^ 2))) (hAinv y)
              change iteratedFDeriv ℝ k ((fun v : Ed d => ‖v - 0‖ ^ 2) - fun _ => W ^ 2) (hAinv y) = _
              rw [hsub, Pi.sub_apply, iteratedFDeriv_const_zero_of_pos hk_pos, sub_zero]
            rw [hsub_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hW_pos))]
            have hns := norm_iteratedFDeriv_norm_sq_sub_le (0 : Ed d) (hAinv y) k hk_pos
            rw [sub_zero] at hns
            refine (mul_le_mul_of_nonneg_left hns (inv_nonneg.mpr (sq_nonneg W))).trans ?_
            split_ifs with hk1 hk2
            · subst hk1
              simp only [Nat.cast_one, Real.rpow_neg_one]
              have h1 : (W ^ 2)⁻¹ * (2 * ‖hAinv y‖) ≤ (96 * D_inv) * W⁻¹ := by
                calc (W ^ 2)⁻¹ * (2 * ‖hAinv y‖)
                    ≤ (W ^ 2)⁻¹ * (2 * (48 * D_inv * W)) := by
                      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (sq_nonneg W))
                  _ = (96 * D_inv) * W⁻¹ := by field_simp [hW_pos.ne']; ring
              have hCq_1 : 96 * D_inv ≤ C_q := by
                have := le_max_right (1 : ℝ) (4 * (48 * D_inv) ^ 2 + 192 * D_inv + 8)
                nlinarith [sq_nonneg (48 * D_inv)]
              exact h1.trans (mul_le_mul_of_nonneg_right hCq_1 (inv_nonneg.mpr hW_pos.le))
            · subst hk2
              have h2 : (W ^ 2)⁻¹ * 2 = 2 * W ^ (-((2 : ℕ) : ℝ)) := by
                rw [Nat.cast_ofNat, Real.rpow_neg hW_pos.le, Real.rpow_two]; ring
              rw [h2]
              have hCq_2 : 2 ≤ C_q := by
                have := le_max_right (1 : ℝ) (4 * (48 * D_inv) ^ 2 + 192 * D_inv + 8)
                nlinarith [sq_nonneg (48 * D_inv)]
              exact mul_le_mul_of_nonneg_right hCq_2 (by positivity)
            · rw [mul_zero]; positivity
        have hhAinv_bd : ∀ k, 1 ≤ k → k ≤ i →
            ‖iteratedFDeriv ℝ k hAinv y‖ ≤ (2 * D_inv) * W ^ (1 - (k : ℝ)) := by
          intro k hk1 hki
          have hclm := A.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
            ((hinv_cd hz hUz hR (by linarith)).1) (n := k) (by simp)
          change ‖iteratedFDeriv ℝ k (A.toContinuousLinearMap ∘ Part4aEqualAreaAndDiv.eaChartInv d z U R) y‖ ≤ _
          refine hclm.trans ?_
          have hinv_k := (hinv_cd hz hUz hR (by linarith)).2 k hk1 (le_trans (le_trans hki hi) (le_max_right 1 m))
          have hpow : R ^ (1 - (k : ℝ)) ≤ W ^ (1 - (k : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hW_pos hW_le_R (by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
              linarith)
          calc ‖A.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ k (Part4aEqualAreaAndDiv.eaChartInv d z U R) y‖
              ≤ 2 * (C_inv * R ^ (1 - (k : ℝ))) :=
                mul_le_mul hAnorm hinv_k (norm_nonneg _) (by norm_num)
            _ ≤ 2 * (D_inv * W ^ (1 - (k : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                exact mul_le_mul (le_max_right 1 C_inv) hpow (by positivity) (by positivity)
            _ = (2 * D_inv) * W ^ (1 - (k : ℝ)) := by ring
        have hf_bd : ∀ k, 1 ≤ k → k ≤ i →
            ‖iteratedFDeriv ℝ k fFun y‖ ≤ C_comp * r ^ (-(k : ℝ)) := by
          intro k hk1 hki
          have hcomp := norm_iteratedFDeriv_comp_rescaled Metric.isOpen_ball isOpen_univ
            (Set.mapsTo_univ _ _) hy_ball hgq_cd.contDiffOn hhAinv_on (n := k) (by simp)
            hW_pos (by positivity) (show 1 ≤ 2 * D_inv by linarith)
            (fun l hl => hgq_bd l (by omega))
            (fun l hl1 hlk => hhAinv_bd l hl1 (by omega))
          have hsmul := iteratedFDeriv_const_smul_apply' (i := k) (a := W / r) (x := y)
            ((hgq_cd.comp_contDiffOn hhAinv_on).contDiffAt (Metric.isOpen_ball.mem_nhds hy_ball) |>.of_le (by simp))
          change ‖iteratedFDeriv ℝ k (fun x => (W / r) • (g_quad ∘ hAinv) x) y‖ ≤ _
          rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hW_pos hr_pos)]
          refine (mul_le_mul_of_nonneg_left hcomp (div_nonneg hW_pos.le hr_pos.le)).trans ?_
          have hfact : (k.factorial : ℝ) ≤ (m.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          have hDpow : (2 * D_inv) ^ k ≤ (2 * D_inv) ^ m :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have hratio : (W / r) * W ^ (-(k : ℝ)) = (r / W) ^ (k - 1) * r ^ (-(k : ℝ)) := by
            have hk_eq : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_sub hk1, Nat.cast_one]; ring
            rw [← Real.rpow_natCast (r / W) (k - 1), Real.div_rpow hr_pos.le hW_pos.le,
              div_eq_mul_inv, div_eq_mul_inv, Real.rpow_neg hW_pos.le, Real.rpow_neg hr_pos.le]
            have h1 : W ^ (k : ℝ) = W ^ ((k - 1 : ℕ) : ℝ) * W := by
              rw [hk_eq, Real.rpow_add hW_pos, Real.rpow_one]
            have h2 : r ^ (k : ℝ) = r ^ ((k - 1 : ℕ) : ℝ) * r := by
              rw [hk_eq, Real.rpow_add hr_pos, Real.rpow_one]
            rw [h1, h2]
            field_simp [hW_pos.ne', hr_pos.ne', (Real.rpow_pos_of_pos hW_pos _).ne',
              (Real.rpow_pos_of_pos hr_pos _).ne']
          have h8 : (r / W) ^ (k - 1) ≤ (8 : ℝ) ^ m := by
            have hle8 : r / W ≤ 8 := (div_le_iff₀ hW_pos).mpr (by linarith)
            exact (pow_le_pow_left₀ (by positivity) hle8 (k - 1)).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          calc (W / r) * ((k.factorial : ℝ) * C_q * (2 * D_inv) ^ k * W ^ (-(k : ℝ)))
              = (k.factorial : ℝ) * C_q * (2 * D_inv) ^ k * ((W / r) * W ^ (-(k : ℝ))) := by ring
            _ = (k.factorial : ℝ) * C_q * (2 * D_inv) ^ k * ((r / W) ^ (k - 1) * r ^ (-(k : ℝ))) := by rw [hratio]
            _ ≤ (m.factorial : ℝ) * C_q * (2 * D_inv) ^ m * ((8 : ℝ) ^ m * r ^ (-(k : ℝ))) := by
                refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right h8 (by positivity))
                  (by positivity) (by positivity)
                exact mul_le_mul (mul_le_mul_of_nonneg_right hfact (by positivity)) hDpow
                  (by positivity) (by positivity)
            _ = C_comp * r ^ (-(k : ℝ)) := by ring
        rw [hF_eq]
        have hcomp2 := norm_iteratedFDeriv_comp_unit_scale Metric.isOpen_ball isOpen_univ
          (Set.mapsTo_univ _ _) hy_ball smoothStepNeg_contDiff.contDiffOn
          (contDiffOn_const.mul (hgq_cd.comp_contDiffOn hhAinv_on)) (n := i) (by simp)
          hr_pos (by positivity) (le_max_left 1 C_comp)
          (fun l hl => hst_bd l (by omega) _)
          (fun l hl1 hli => (hf_bd l hl1 hli).trans
            (mul_le_mul_of_nonneg_right (le_max_right 1 C_comp) (by positivity)))
        refine hcomp2.trans ?_
        have hfact : (i.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
        have hpow : (max 1 C_comp) ^ i ≤ (max 1 C_comp) ^ m := pow_le_pow_right₀ (le_max_left _ _) hi
        calc (i.factorial : ℝ) * M_st * (max 1 C_comp) ^ i * r ^ (-(i : ℝ))
            ≤ (m.factorial : ℝ) * M_st * (max 1 C_comp) ^ m * r ^ (-(i : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul (mul_le_mul_of_nonneg_right hfact (by positivity)) hpow
                (by positivity) (by positivity)
          _ = C_loc * r ^ (-(i : ℝ)) := rfl
    exact norm_iteratedFDeriv_mul_rescaled_on Metric.isOpen_ball hr_pos (by positivity) (by positivity)
      (hχ_cd.contDiffOn.of_le (by simp)) (hF_on.of_le (by simp)) hy_ball hχ_bd hF_bd hj

/-- Extend a family of `K` ellipsoids by prepending the identity map for the ambient ball `‖u‖ ≤ W`. -/
noncomputable def extEllipsoids {d K : ℕ} (A : Fin K → (Ed d ≃L[ℝ] Ed d)) :
    Fin (K + 1) → (Ed d ≃L[ℝ] Ed d) :=
  Fin.cons (ContinuousLinearEquiv.refl ℝ (Ed d)) A

lemma extEllipsoids_det_one {d K : ℕ} {A : Fin K → (Ed d ≃L[ℝ] Ed d)}
    (hdet : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1) (k : Fin (K + 1)) :
    |LinearMap.det (extEllipsoids A k).toLinearMap| = 1 := by
  refine Fin.cases ?_ (fun j => hdet j) k
  change |LinearMap.det (LinearMap.id : Ed d →ₗ[ℝ] Ed d)| = 1
  simp

lemma extEllipsoids_bilip {d K : ℕ} {A : Fin K → (Ed d ≃L[ℝ] Ed d)}
    (hbil : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖)
    (k : Fin (K + 1)) (u : Ed d) :
    (1 / 2) * ‖u‖ ≤ ‖extEllipsoids A k u‖ ∧ ‖extEllipsoids A k u‖ ≤ 2 * ‖u‖ := by
  refine Fin.cases ?_ (fun j => hbil j u) k
  simp only [extEllipsoids, Fin.cons_zero, ContinuousLinearEquiv.refl_apply]
  constructor <;> linarith [norm_nonneg u]

/-! ## Section 5: Area-Preserving Pushforward, Collar Trimming, and Disjoint Union -/

lemma eaChart_sigma_change_of_vars {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {z : Amb d} (hz : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (hUz : ∀ u, ⟪U u, z⟫_ℝ = 0)
    {W : ℝ} (hW : 0 ≤ W) (hWR : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    (A : Ed d ≃L[ℝ] Ed d) (hdet : |LinearMap.det A.toLinearMap| = 1)
    (hbil : ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A u‖ ∧ ‖A u‖ ≤ 2 * ‖u‖)
    {U_pre : Set (Ed d)} (hU_sub : U_pre ⊆ Metric.closedBall (0 : Ed d) W)
    (f : Amb d → ℝ) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    let Φ : Amb d → Amb d := fun y =>
      Part4aEqualAreaAndDiv.eaChart d z U R (A (Part4aEqualAreaAndDiv.eaChartInv d z U R y))
    (N : ℝ) * ∫ y : S d,
        (if R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' (A '' U_pre)
         then f (R • (y : Amb d)) else 0) ∂(sigma d) =
      (N : ℝ) * ∫ y : S d,
        (if R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_pre
         then f (Φ (R • (y : Amb d))) else 0) ∂(sigma d) := by
  intro R Φ
  have hR_pos : 0 < R := scaleR_pos hN
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have h2W_lt : 2 * W < Part4aEqualAreaAndDiv.c_ea d * R := by
    have := Part4aEqualAreaAndDiv.c_ea'_pos d hd; nlinarith
  have hsub_ball1 : A '' U_pre ⊆ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
    rintro _ ⟨u, hu, rfl⟩
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hU_sub hu
    simp only [Metric.mem_ball, dist_zero_right]; linarith [(hbil u).2]
  have hsub_ball0 : U_pre ⊆ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := fun u hu => by
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hU_sub hu
    simp only [Metric.mem_ball, dist_zero_right]; linarith
  have hL_int := eaChart_N_sigma_integral hd hN hz hUz
    (f := fun x => if x ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' (A '' U_pre) then f x else 0)
    (fun x hx => by
      have : x ∉ Part4aEqualAreaAndDiv.eaChart d z U R '' (A '' U_pre) :=
        fun hm => hx (Set.image_mono hsub_ball1 hm)
      simp [this])
  have hR_int := eaChart_N_sigma_integral hd hN hz hUz
    (f := fun x => if x ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_pre then f (Φ x) else 0)
    (fun x hx => by
      have : x ∉ Part4aEqualAreaAndDiv.eaChart d z U R '' U_pre :=
        fun hm => hx (Set.image_mono hsub_ball0 hm)
      simp [this])
  change (N : ℝ) * ∫ y : S d,
      (if R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' (A '' U_pre) then f (R • (y : Amb d)) else 0) ∂(sigma d) =
    (N : ℝ) * ∫ y : S d,
      (if R • (y : Amb d) ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_pre then f (Φ (R • (y : Amb d))) else 0) ∂(sigma d)
  rw [hL_int, hR_int]
  congr 1
  have hL : ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
      (if Part4aEqualAreaAndDiv.eaChart d z U R u ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' (A '' U_pre)
       then f (Part4aEqualAreaAndDiv.eaChart d z U R u) else 0) =
      ∫ u : Ed d, (if u ∈ A '' U_pre then f (Part4aEqualAreaAndDiv.eaChart d z U R u) else 0) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)
    · rw [Set.indicator_of_mem hu]
      have hiff : Part4aEqualAreaAndDiv.eaChart d z U R u ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' (A '' U_pre) ↔
          u ∈ A '' U_pre := by
        constructor
        · rintro ⟨u', hu', heq⟩
          have h1 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos (Metric.ball_subset_closedBall hu)
          have h2 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos
            (Metric.ball_subset_closedBall (hsub_ball1 hu'))
          rw [show u = u' by rw [← h1, ← h2, heq]]; exact hu'
        · exact fun h => ⟨u, h, rfl⟩
      simp [hiff]
    · rw [Set.indicator_of_notMem hu]
      have hnot : u ∉ A '' U_pre := fun hm => hu (hsub_ball1 hm)
      simp [hnot]
  have hR : ∫ u in Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R),
      (if Part4aEqualAreaAndDiv.eaChart d z U R u ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_pre
       then f (Φ (Part4aEqualAreaAndDiv.eaChart d z U R u)) else 0) =
      ∫ u : Ed d, (if u ∈ U_pre then f (Part4aEqualAreaAndDiv.eaChart d z U R (A u)) else 0) := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : u ∈ Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)
    · rw [Set.indicator_of_mem hu]
      have hinv := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos (Metric.ball_subset_closedBall hu)
      have hiff : Part4aEqualAreaAndDiv.eaChart d z U R u ∈ Part4aEqualAreaAndDiv.eaChart d z U R '' U_pre ↔
          u ∈ U_pre := by
        constructor
        · rintro ⟨u', hu', heq⟩
          have h2 := Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos
            (Metric.ball_subset_closedBall (hsub_ball0 hu'))
          rw [show u = u' by rw [← hinv, ← h2, heq]]; exact hu'
        · exact fun h => ⟨u, h, rfl⟩
      by_cases hum : u ∈ U_pre
      · simp only [hiff, hum, ite_true, Φ, hinv]
      · simp [hiff, hum]
    · rw [Set.indicator_of_notMem hu]
      have hnot : u ∉ U_pre := fun hm => hu (hsub_ball0 hm)
      simp [hnot]
  rw [hL, hR]
  have hmp := measurePreserving_cle_of_det_one A hdet
  rw [← hmp.integral_comp' (g := fun v : Ed d =>
    if v ∈ A '' U_pre then f (Part4aEqualAreaAndDiv.eaChart d z U R v) else 0)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change (if A u ∈ A '' U_pre then f (Part4aEqualAreaAndDiv.eaChart d z U R (A u)) else 0) = _
  simp [A.injective.mem_set_image]

/-- Pushforward of `HasClippedCount` under an area-preserving chart map `Φ = eaChart ∘ A ∘ eaChartInv`. -/
theorem hasClippedCount_eaPushforward {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp_hi : p < 1) (m : ℕ) :
    ∃ (c_pf C_pf : ℝ), 0 < c_pf ∧ 1 ≤ C_pf ∧
      ∀ {N n₁ n₂ : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d} {C_E : ℝ}
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ c_pf * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (A : Ed d ≃L[ℝ] Ed d) (_ : |LinearMap.det A.toLinearMap| = 1)
        (_ : ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A u‖ ∧ ‖A u‖ ≤ 2 * ‖u‖)
        {U_pre : Set (Ed d)} (_ : U_pre ⊆ Metric.closedBall (0 : Ed d) W),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        let E_pre : Set (Amb d) := Part4aEqualAreaAndDiv.eaChart d z U R '' U_pre
        let E_img : Set (Amb d) := Part4aEqualAreaAndDiv.eaChart d z U R '' (A '' U_pre)
        let Φ : Amb d → Amb d := fun y =>
          Part4aEqualAreaAndDiv.eaChart d z U R (A (Part4aEqualAreaAndDiv.eaChartInv d z U R y))
        MeasurableSet E_img →
        HasClippedCount d N n₁ pts₁ p m C_E E_pre →
        (∃ e : {i : Fin n₁ // R • (pts₁ i : Amb d) ∈ E_pre} ≃
            {j : Fin n₂ // R • (pts₂ j : Amb d) ∈ E_img},
          ∀ i, R • (pts₂ (e i).1 : Amb d) = Φ (R • (pts₁ i.1 : Amb d))) →
        HasClippedCount d N n₂ pts₂ p m (C_pf * C_E) E_img := by
  obtain ⟨C_ea, hC_ea, hea_cd⟩ := Part4aEqualAreaAndDiv.eaChart_contDiff_bounds d hd (max 1 m)
  obtain ⟨C_inv, hC_inv, hinv_cd⟩ := Part4aEqualAreaAndDiv.eaChartInv_contDiff_bounds d hd (max 1 m)
  obtain ⟨C_rad, hC_rad, hrad⟩ := radial_cutoff_iteratedFDeriv_bound (E := Amb d) m
  set D_inv : ℝ := max 1 C_inv
  set D_ea : ℝ := max 1 C_ea
  set c_pf : ℝ := min (Part4aEqualAreaAndDiv.c_ea' d / 64)
    (Part4aEqualAreaAndDiv.c_ea d / (64 * D_inv))
  have hc_pf_pos : 0 < c_pf := lt_min (by have := Part4aEqualAreaAndDiv.c_ea'_pos d hd; positivity)
    (by have := Part4aEqualAreaAndDiv.c_ea_pos d hd; have : 1 ≤ D_inv := le_max_left _ _; positivity)
  set C_Φ : ℝ := max 1 ((m.factorial : ℝ) * D_ea * (2 * D_inv) ^ m)
  set C_comp : ℝ := (m.factorial : ℝ) * C_Φ ^ m
  set C_pf1 : ℝ := (2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * (C_comp * (32 ^ m : ℝ)) * (32 : ℝ) ^ ((d : ℝ) - p)
  set C_pf2 : ℝ := (2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * (C_comp * (16 ^ m : ℝ)) * (16 : ℝ) ^ ((d : ℝ) - p)
  set C_pf : ℝ := max 1 (max C_pf1 C_pf2)
  refine ⟨c_pf, C_pf, hc_pf_pos, le_max_left _ _, fun {N n₁ n₂} hN {pts₁ pts₂ C_E} {z} hz {U} hUz {W} hW1 hWR
      A hdet hbil {U_pre} hU_sub => ?_⟩
  intro R E_pre E_img Φ hE_img_meas hE_pre ⟨e_bij, he_eq⟩
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_pos : 0 < Part4aEqualAreaAndDiv.c_ea' d := Part4aEqualAreaAndDiv.c_ea'_pos d hd
  have hcea_pos : 0 < Part4aEqualAreaAndDiv.c_ea d := Part4aEqualAreaAndDiv.c_ea_pos d hd
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith
  have hc'_le1 : Part4aEqualAreaAndDiv.c_ea' d ≤ 1 := by
    unfold Part4aEqualAreaAndDiv.c_ea' Part4aEqualAreaAndDiv.c_ea
    have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [Part4aEqualAreaAndDiv.delta_ea_le d hd])
    linarith
  have hW_c' : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 64) * R :=
    hWR.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR_pos.le)
  have hW_Dinv : W ≤ (Part4aEqualAreaAndDiv.c_ea d / (64 * D_inv)) * R :=
    hWR.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hR_pos.le)
  have hDinv_ge : 1 ≤ D_inv := le_max_left _ _
  have hDea_ge : 1 ≤ D_ea := le_max_left _ _
  have hW_le_R : W ≤ R := by nlinarith
  have hdp_pos : 0 < (d : ℝ) - p := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hE_pre_2W : ∀ y ∈ E_pre, ‖y - R • z‖ ≤ 2 * W := by
    rintro _ ⟨u, hu, rfl⟩
    have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hU_sub hu
    have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
      simp only [Metric.mem_closedBall, dist_zero_right]; nlinarith
    have h0_cb : (0 : Ed d) ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
      Metric.mem_closedBall_self (by positivity)
    have hbil0 := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos hu_cb h0_cb).2
    rw [Part4aEqualAreaAndDiv.eaChart_zero d hd z U R, sub_zero] at hbil0; linarith
  -- Exact identity: `ptsEvalOn ... pts₂ E_img ψ = ptsEvalOn ... pts₁ E_pre (ψ ∘ Φ)`
  have heval_eq : ∀ ψ : Amb d → ℝ,
      ptsEvalOn d N n₂ pts₂ E_img ψ = ptsEvalOn d N n₁ pts₁ E_pre (fun y => ψ (Φ y)) := by
    intro ψ
    unfold ptsEvalOn; dsimp only
    have hsum : (∑ j : Fin n₂, E_img.indicator ψ (R • (pts₂ j : Amb d))) =
        ∑ i : Fin n₁, E_pre.indicator (fun y => ψ (Φ y)) (R • (pts₁ i : Amb d)) := by
      rw [sum_indicator_eq_sum_subtype E_img (fun j : Fin n₂ => R • (pts₂ j : Amb d)) ψ,
        sum_indicator_eq_sum_subtype E_pre (fun i : Fin n₁ => R • (pts₁ i : Amb d)) (fun y => ψ (Φ y))]
      exact (Fintype.sum_equiv e_bij.symm _ _ fun j => by
        have h1 := he_eq (e_bij.symm j)
        rw [Equiv.apply_symm_apply] at h1; rw [h1])
    have hint := eaChart_sigma_change_of_vars hd hN hz hUz hW_pos.le (by linarith) A hdet hbil hU_sub ψ
    have hint' : (N : ℝ) * ∫ y : S d, E_img.indicator ψ (R • (y : Amb d)) ∂(sigma d) =
        (N : ℝ) * ∫ y : S d, E_pre.indicator (fun w => ψ (Φ w)) (R • (y : Amb d)) ∂(sigma d) := by
      simpa only [Set.indicator_apply] using hint
    change (∑ j : Fin n₂, E_img.indicator ψ (R • (pts₂ j : Amb d))) -
        (N : ℝ) * ∫ y : S d, E_img.indicator ψ (R • (y : Amb d)) ∂(sigma d) =
      (∑ i : Fin n₁, E_pre.indicator (fun w => ψ (Φ w)) (R • (pts₁ i : Amb d))) -
        (N : ℝ) * ∫ y : S d, E_pre.indicator (fun w => ψ (Φ w)) (R • (y : Amb d)) ∂(sigma d)
    rw [hsum, hint']
  -- Smoothness and derivative bounds of `Φ` on `Metric.ball (R • z) (16 * W)`
  have hinv_on : ContDiffOn ℝ ∞ (Part4aEqualAreaAndDiv.eaChartInv d z U R)
      (Metric.ball (R • z) (16 * W)) := fun y hy => by
    have hy' : ‖y - R • z‖ ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
      have : ‖y - R • z‖ < 16 * W := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      linarith
    exact (hinv_cd hz hUz hR_pos hy').1.contDiffWithinAt
  have hAinv_maps : Set.MapsTo (fun y => A (Part4aEqualAreaAndDiv.eaChartInv d z U R y))
      (Metric.ball (R • z) (16 * W)) (Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)) := by
    intro y hy
    have hy' : ‖y - R • z‖ < 16 * W := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h0 : Part4aEqualAreaAndDiv.eaChartInv d z U R (R • z) = 0 := by
      have h0_cb : (0 : Ed d) ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) :=
        Metric.mem_closedBall_self (by positivity)
      rw [← Part4aEqualAreaAndDiv.eaChart_zero d hd z U R]
      exact Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos h0_cb
    have hcb := (convex_closedBall (R • z) (16 * W)).norm_image_sub_le_of_norm_fderiv_le
      (f := Part4aEqualAreaAndDiv.eaChartInv d z U R) (C := D_inv)
      (fun x hx => by
        have hx' : ‖x - R • z‖ ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
          have : ‖x - R • z‖ ≤ 16 * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          linarith
        exact (hinv_cd hz hUz hR_pos hx').1.differentiableAt (by simp))
      (fun x hx => by
        have hx' : ‖x - R • z‖ ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
          have : ‖x - R • z‖ ≤ 16 * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
          linarith
        rw [← norm_iteratedFDeriv_one]
        have h1 := (hinv_cd hz hUz hR_pos hx').2 1 le_rfl (le_max_left 1 m)
        rw [Nat.cast_one, sub_self, Real.rpow_zero, mul_one] at h1
        exact h1.trans (le_max_right 1 C_inv))
      (Metric.mem_closedBall_self (by positivity))
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy'.le)
    rw [h0, sub_zero] at hcb
    have hAu : ‖A (Part4aEqualAreaAndDiv.eaChartInv d z U R y)‖ ≤ 32 * D_inv * W := by
      have h1 := (hbil (Part4aEqualAreaAndDiv.eaChartInv d z U R y)).2
      have h2 : D_inv * ‖y - R • z‖ ≤ D_inv * (16 * W) := mul_le_mul_of_nonneg_left hy'.le (by positivity)
      linarith
    have hmul_D : 32 * D_inv * W ≤ (1 / 2) * (Part4aEqualAreaAndDiv.c_ea d * R) := by
      have h1 := mul_le_mul_of_nonneg_left hW_Dinv (show (0 : ℝ) ≤ 32 * D_inv by positivity)
      have h2 : 32 * D_inv * (Part4aEqualAreaAndDiv.c_ea d / (64 * D_inv) * R) =
          (1 / 2) * (Part4aEqualAreaAndDiv.c_ea d * R) := by
        have hDne : D_inv ≠ 0 := by linarith
        field_simp [hDne]; ring
      linarith
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [mul_pos hcea_pos hR_pos]
  have hea_on : ContDiffOn ℝ ∞ (Part4aEqualAreaAndDiv.eaChart d z U R)
      (Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R)) := fun u hu =>
    (hea_cd hz hUz hR_pos (Metric.ball_subset_closedBall hu)).1.contDiffWithinAt
  have hΦ_on : ContDiffOn ℝ ∞ Φ (Metric.ball (R • z) (16 * W)) :=
    hea_on.comp (A.toContinuousLinearMap.contDiff.comp_contDiffOn hinv_on) hAinv_maps
  have hΦ_bd : ∀ y ∈ Metric.ball (R • z) (16 * W), ∀ k, 1 ≤ k → k ≤ m →
      ‖iteratedFDeriv ℝ k Φ y‖ ≤ C_Φ * R ^ (1 - (k : ℝ)) := by
    intro y hy k hk1 hkm
    have hy' : ‖y - R • z‖ ≤ Part4aEqualAreaAndDiv.c_ea' d * R := by
      have : ‖y - R • z‖ < 16 * W := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      linarith
    have hu_ball : A (Part4aEqualAreaAndDiv.eaChartInv d z U R y) ∈
        Metric.ball (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := hAinv_maps hy
    have hAnorm : ‖A.toContinuousLinearMap‖ ≤ 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => (hbil v).2
    have hcomp := norm_iteratedFDeriv_comp_rescaled Metric.isOpen_ball Metric.isOpen_ball
      hAinv_maps hy hea_on (A.toContinuousLinearMap.contDiff.comp_contDiffOn hinv_on) (n := k) (by simp)
      hR_pos (show 0 ≤ D_ea * R by positivity) (show 1 ≤ 2 * D_inv by linarith)
      (fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
        · rw [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
          have hlt_sq : ‖A (Part4aEqualAreaAndDiv.eaChartInv d z U R y)‖ <
              Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) * R := by
            have h1 : ‖A (Part4aEqualAreaAndDiv.eaChartInv d z U R y)‖ < Part4aEqualAreaAndDiv.c_ea d * R := by
              simpa [Metric.mem_ball, dist_zero_right] using hu_ball
            unfold Part4aEqualAreaAndDiv.c_ea at h1
            have : 0 < Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) :=
              Real.sqrt_pos.mpr (Part4aEqualAreaAndDiv.delta_ea_pos d hd)
            nlinarith
          rw [Part4aEqualAreaAndDiv.eaChart_norm d hd hz hUz hR_pos hlt_sq]
          nlinarith
        · have hi_b := (hea_cd hz hUz hR_pos (Metric.ball_subset_closedBall hu_ball)).2.1 i hi_pos
            (le_trans (le_trans hi hkm) (le_max_right 1 m))
          have hpow : R ^ (1 - (i : ℝ)) = R * R ^ (-(i : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add hR_pos, Real.rpow_one]
          rw [hpow] at hi_b
          calc ‖iteratedFDeriv ℝ i (Part4aEqualAreaAndDiv.eaChart d z U R)
                (A (Part4aEqualAreaAndDiv.eaChartInv d z U R y))‖
              ≤ C_ea * (R * R ^ (-(i : ℝ))) := hi_b
            _ ≤ D_ea * (R * R ^ (-(i : ℝ))) :=
                mul_le_mul_of_nonneg_right (le_max_right 1 C_ea) (by positivity)
            _ = (D_ea * R) * R ^ (-(i : ℝ)) := by ring)
      (fun i hi1 hik => by
        have hclm := A.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
          (hinv_cd hz hUz hR_pos hy').1 (n := i) (by simp)
        change ‖iteratedFDeriv ℝ i (A.toContinuousLinearMap ∘ Part4aEqualAreaAndDiv.eaChartInv d z U R) y‖ ≤ _
        refine hclm.trans ?_
        have hinv_i := (hinv_cd hz hUz hR_pos hy').2 i hi1 (le_trans (le_trans hik hkm) (le_max_right 1 m))
        calc ‖A.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ i (Part4aEqualAreaAndDiv.eaChartInv d z U R) y‖
            ≤ 2 * (C_inv * R ^ (1 - (i : ℝ))) := mul_le_mul hAnorm hinv_i (norm_nonneg _) (by norm_num)
          _ ≤ 2 * (D_inv * R ^ (1 - (i : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right 1 C_inv) (by positivity))
                (by norm_num)
          _ = (2 * D_inv) * R ^ (1 - (i : ℝ)) := by ring)
    refine hcomp.trans ?_
    have hpow : R * R ^ (-(k : ℝ)) = R ^ (1 - (k : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hR_pos, Real.rpow_one]
    have hfact : (k.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hkm
    have hDpow : (2 * D_inv) ^ k ≤ (2 * D_inv) ^ m := pow_le_pow_right₀ (by linarith) hkm
    calc (k.factorial : ℝ) * (D_ea * R) * (2 * D_inv) ^ k * R ^ (-(k : ℝ))
        = ((k.factorial : ℝ) * D_ea * (2 * D_inv) ^ k) * (R * R ^ (-(k : ℝ))) := by ring
      _ = ((k.factorial : ℝ) * D_ea * (2 * D_inv) ^ k) * R ^ (1 - (k : ℝ)) := by rw [hpow]
      _ ≤ ((m.factorial : ℝ) * D_ea * (2 * D_inv) ^ m) * R ^ (1 - (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hfact (by positivity)) hDpow
            (by positivity) (by positivity)
      _ ≤ C_Φ * R ^ (1 - (k : ℝ)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  -- Helper: localized composition `ψ_loc y = if ‖y - R • z‖ < 12 * W then stressChi (‖y - y_c‖ / (r_loc / 2)) * ψ (Φ y) else 0`
  have hloc_bound : ∀ (y_c : Amb d) (r_loc B_loc : ℝ) (ψ : Amb d → ℝ),
      ‖y_c‖ = R → ‖y_c - R • z‖ ≤ 2 * W → 1 ≤ r_loc → r_loc ≤ 8 * W → 0 ≤ B_loc →
      ContDiff ℝ (m : ℕ) ψ →
      (∀ j ≤ m, ∀ w : Amb d, ‖iteratedFDeriv ℝ j ψ w‖ ≤ B_loc * r_loc ^ (-(j : ℝ))) →
      (∀ y ∈ E_pre, ψ (Φ y) ≠ 0 → ‖y - y_c‖ ≤ r_loc / 2) →
      |ptsEvalOn d N n₁ pts₁ E_pre (fun y => ψ (Φ y))| ≤
        C_E * ((2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * (C_comp * B_loc)) * r_loc ^ ((d : ℝ) - p) := by
    intro y_c r_loc B_loc ψ hyc_norm hyc_z hr1 hr8W hBloc hψ_cd hψ_bd hsupp_E
    have hr_pos : 0 < r_loc := by linarith
    have hr_le_R : r_loc ≤ R := by nlinarith
    let χ : Amb d → ℝ := fun y => stressChi (‖y - y_c‖ / (r_loc / 2))
    let ψ' : Amb d → ℝ := fun y => if ‖y - R • z‖ < 12 * W then χ y * ψ (Φ y) else 0
    have hcongr : ptsEvalOn d N n₁ pts₁ E_pre (fun y => ψ (Φ y)) = ptsEvalOn d N n₁ pts₁ E_pre ψ' := by
      refine ptsEvalOn_congr fun y hy => ?_
      have hyz : ‖R • (y : Amb d) - R • z‖ < 12 * W := by linarith [hE_pre_2W _ hy]
      change ψ (Φ (R • (y : Amb d))) =
        if ‖R • (y : Amb d) - R • z‖ < 12 * W then χ (R • (y : Amb d)) * ψ (Φ (R • (y : Amb d))) else 0
      simp only [hyz, ite_true]
      by_cases h0 : ψ (Φ (R • (y : Amb d))) = 0
      · rw [h0, mul_zero]
      · have hyc : ‖R • (y : Amb d) - y_c‖ ≤ r_loc / 2 := hsupp_E _ hy h0
        have hχ1 : χ (R • (y : Amb d)) = 1 :=
          stressChi_one_of_Icc (by positivity) ((div_le_one (by positivity)).mpr hyc)
        rw [hχ1, one_mul]
    rw [hcongr]
    have hψ'_supp : ∀ y : Amb d, r_loc < ‖y - y_c‖ → ψ' y = 0 := fun y hy => by
      dsimp only [ψ']
      split_ifs
      · have h2 : 2 ≤ ‖y - y_c‖ / (r_loc / 2) := by rw [le_div_iff₀ (by positivity)]; linarith
        rw [show χ y = 0 from stressChi_zero_of_two_le h2, zero_mul]
      · rfl
    have hχ_cd : ContDiff ℝ ∞ χ := radial_cutoff_contDiff y_c (r_loc / 2)
    have hψΦ_on : ContDiffOn ℝ (m : ℕ) (fun y => ψ (Φ y)) (Metric.ball (R • z) (16 * W)) :=
      hψ_cd.contDiffOn.comp (hΦ_on.of_le (by simp)) (Set.mapsTo_univ _ _)
    have hψ'_eq_on : Set.EqOn ψ' (fun y => χ y * ψ (Φ y)) (Metric.ball (R • z) (12 * W)) := fun y hy => by
      have hy' : ‖y - R • z‖ < 12 * W := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      simp only [ψ', hy', ite_true]
    have hψ'_cd : ContDiff ℝ (m : ℕ) ψ' := by
      rw [contDiff_iff_contDiffAt]
      intro y
      by_cases hy : r_loc < ‖y - y_c‖
      · have hopen : IsOpen {x : Amb d | r_loc < ‖x - y_c‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        exact contDiffAt_const.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun x hx => hψ'_supp x hx)
      · push Not at hy
        have hy12 : y ∈ Metric.ball (R • z) (12 * W) := by
          simp only [Metric.mem_ball, dist_eq_norm]
          have htri := norm_add_le (y - y_c) (y_c - R • z)
          rw [sub_add_sub_cancel] at htri; linarith
        have hev : Filter.EventuallyEq (𝓝 y) ψ' (fun x => χ x * ψ (Φ x)) :=
          Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy12) hψ'_eq_on
        have hcd_on : ContDiffOn ℝ (m : ℕ) (fun x => χ x * ψ (Φ x)) (Metric.ball (R • z) (12 * W)) :=
          (hχ_cd.contDiffOn.of_le (by simp)).mul
            (hψΦ_on.mono (Metric.ball_subset_ball (by linarith)))
        exact (hcd_on.contDiffAt (Metric.isOpen_ball.mem_nhds hy12)).congr_of_eventuallyEq hev
    have hψ'_bd : ∀ j ≤ m, ∀ y : Amb d,
        ‖iteratedFDeriv ℝ j ψ' y‖ ≤ ((2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * (C_comp * B_loc)) * r_loc ^ (-(j : ℝ)) := by
      intro j hj y
      by_cases hy : r_loc < ‖y - y_c‖
      · have hopen : IsOpen {x : Amb d | r_loc < ‖x - y_c‖} :=
          isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        have hev : Filter.EventuallyEq (𝓝 y) ψ' (fun _ => (0 : ℝ)) :=
          Filter.eventuallyEq_of_mem (hopen.mem_nhds hy) fun x hx => hψ'_supp x hx
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        cases j with
        | zero => simp; positivity
        | succ j' => rw [iteratedFDeriv_const_zero_of_pos (by omega), norm_zero]; positivity
      · push Not at hy
        have hy12 : y ∈ Metric.ball (R • z) (12 * W) := by
          simp only [Metric.mem_ball, dist_eq_norm]
          have htri := norm_add_le (y - y_c) (y_c - R • z)
          rw [sub_add_sub_cancel] at htri; linarith
        have hy16 : y ∈ Metric.ball (R • z) (16 * W) := Metric.ball_subset_ball (by linarith) hy12
        have hev : Filter.EventuallyEq (𝓝 y) ψ' (fun x => χ x * ψ (Φ x)) :=
          Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hy12) hψ'_eq_on
        rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds]
        have hχ_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i χ y‖ ≤ (C_rad * (2 ^ m : ℝ)) * r_loc ^ (-(i : ℝ)) := by
          intro i hi
          have h1 := hrad y_c (r_loc / 2) (by positivity) i hi y
          refine h1.trans ?_
          have h2 : (r_loc / 2) ^ (-(i : ℝ)) = (2 : ℝ) ^ (i : ℝ) * r_loc ^ (-(i : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hr_pos.le (by norm_num),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              inv_inv]; ring
          have h2i : (2 : ℝ) ^ (i : ℝ) ≤ (2 ^ m : ℝ) := by
            rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hi
          rw [h2]
          calc C_rad * ((2 : ℝ) ^ (i : ℝ) * r_loc ^ (-(i : ℝ)))
              = (C_rad * (2 : ℝ) ^ (i : ℝ)) * r_loc ^ (-(i : ℝ)) := by ring
            _ ≤ (C_rad * (2 ^ m : ℝ)) * r_loc ^ (-(i : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2i (by positivity)) (by positivity)
        have hψΦ_bd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun x => ψ (Φ x)) y‖ ≤
            (C_comp * B_loc) * r_loc ^ (-(i : ℝ)) := by
          intro i hi
          have hcomp := norm_iteratedFDeriv_comp_rescaled Metric.isOpen_ball isOpen_univ
            (Set.mapsTo_univ _ _) hy16 hψ_cd.contDiffOn (hΦ_on.of_le (by simp)) (n := i) (by exact_mod_cast hi)
            hr_pos hBloc (le_max_left 1 _)
            (fun l hl => hψ_bd l (by omega) (Φ y))
            (fun l hl1 hli => (hΦ_bd y hy16 l hl1 (by omega)).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr_pos hr_le_R (by
                have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
                linarith)) (by positivity)))
          refine hcomp.trans ?_
          have hfact : (i.factorial : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
          have hpow : C_Φ ^ i ≤ C_Φ ^ m := pow_le_pow_right₀ (le_max_left 1 _) hi
          calc (i.factorial : ℝ) * B_loc * C_Φ ^ i * r_loc ^ (-(i : ℝ))
              = ((i.factorial : ℝ) * C_Φ ^ i * B_loc) * r_loc ^ (-(i : ℝ)) := by ring
            _ ≤ ((m.factorial : ℝ) * C_Φ ^ m * B_loc) * r_loc ^ (-(i : ℝ)) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hBloc) (by positivity)
                exact mul_le_mul hfact hpow (by positivity) (by positivity)
            _ = (C_comp * B_loc) * r_loc ^ (-(i : ℝ)) := by ring
        exact norm_iteratedFDeriv_mul_rescaled_on Metric.isOpen_ball hr_pos (by positivity) (by positivity)
          (hχ_cd.contDiffOn.of_le (by simp))
          (hψΦ_on.mono (Metric.ball_subset_ball (by linarith)))
          hy12 hχ_bd hψΦ_bd hj
    exact hE_pre.2.2 y_c r_loc ((2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * (C_comp * B_loc)) ψ'
      hyc_norm hr1 (by nlinarith) (by positivity) hψ'_cd hψ'_supp hψ'_bd
  -- Main proof of `HasClippedCount` on `E_img`
  refine ⟨hE_img_meas, mul_nonneg (by linarith [le_max_left (1 : ℝ) (max C_pf1 C_pf2)]) hE_pre.2.1,
    fun x₀ t B ψ _hx₀ ht1 _ht3 hB hψ_cd hψ_supp hψ_bd => ?_⟩
  rw [heval_eq]
  by_cases hall0 : ∀ y ∈ E_pre, ψ (Φ y) = 0
  · have hz0 : ptsEvalOn d N n₁ pts₁ E_pre (fun y => ψ (Φ y)) = 0 := by
      rw [← ptsEvalOn_zero d N n₁ pts₁ E_pre]
      exact ptsEvalOn_congr fun y hy => hall0 _ hy
    rw [hz0, abs_zero]
    have := hE_pre.2.1; have : (0 : ℝ) ≤ C_pf := by linarith [le_max_left (1 : ℝ) (max C_pf1 C_pf2)]
    positivity
  · push Not at hall0
    obtain ⟨y₀, hy₀_mem, hy₀_ne⟩ := hall0
    obtain ⟨u₀, hu₀_mem, rfl⟩ := hy₀_mem
    have hu₀W : ‖u₀‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hU_sub hu₀_mem
    have h2W_le_cea : 2 * W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
      have h1 : Part4aEqualAreaAndDiv.c_ea' d * R ≤ Part4aEqualAreaAndDiv.c_ea d * R :=
        mul_le_mul_of_nonneg_right hc'_le_cea hR_pos.le
      linarith
    have hy₀_norm : ‖Part4aEqualAreaAndDiv.eaChart d z U R u₀‖ = R := by
      apply Part4aEqualAreaAndDiv.eaChart_norm d hd hz hUz hR_pos
      have hlt_sq : Part4aEqualAreaAndDiv.c_ea d * R < Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) * R := by
        unfold Part4aEqualAreaAndDiv.c_ea
        have hsq : 0 < Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) :=
          Real.sqrt_pos.mpr (Part4aEqualAreaAndDiv.delta_ea_pos d hd)
        have h1 : Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) / 2 < Real.sqrt (Part4aEqualAreaAndDiv.δ_ea d) := by linarith
        exact mul_lt_mul_of_pos_right h1 hR_pos
      linarith
    have hy₀_x₀ : ‖Φ (Part4aEqualAreaAndDiv.eaChart d z U R u₀) - x₀‖ ≤ t := by
      by_contra hgt; push Not at hgt; exact hy₀_ne (hψ_supp _ hgt)
    have ht_pos : 0 < t := by linarith
    by_cases hsmall : 4 * t ≤ W
    · -- Subcase A: `r_loc = 32 * t ≤ 8 * W`
      have hbd := hloc_bound (Part4aEqualAreaAndDiv.eaChart d z U R u₀) (32 * t) (B * (32 ^ m : ℝ)) ψ
        hy₀_norm (hE_pre_2W _ ⟨u₀, hu₀_mem, rfl⟩) (by linarith) (by linarith) (by positivity) hψ_cd
        (fun j hj w => by
          have h1 := hψ_bd j hj w
          have h2 : t ^ (-(j : ℝ)) = (32 : ℝ) ^ (j : ℝ) * (32 * t) ^ (-(j : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) ht_pos.le, ← mul_assoc,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 32), add_neg_cancel, Real.rpow_zero, one_mul]
          have h32j : (32 : ℝ) ^ (j : ℝ) ≤ (32 ^ m : ℝ) := by
            rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
          rw [h2] at h1
          exact h1.trans (by
            calc B * ((32 : ℝ) ^ (j : ℝ) * (32 * t) ^ (-(j : ℝ)))
                = (B * (32 : ℝ) ^ (j : ℝ)) * (32 * t) ^ (-(j : ℝ)) := by ring
              _ ≤ (B * (32 ^ m : ℝ)) * (32 * t) ^ (-(j : ℝ)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h32j hB) (by positivity)))
        (fun y hy hyne => by
          obtain ⟨u, hu_mem, rfl⟩ := hy
          have huW : ‖u‖ ≤ W := by simpa [Metric.mem_closedBall, dist_zero_right] using hU_sub hu_mem
          have hu_cb : u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
            simp only [Metric.mem_closedBall, dist_zero_right]; linarith
          have hu₀_cb : u₀ ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
            simp only [Metric.mem_closedBall, dist_zero_right]; linarith
          have hAu_cb : A u ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
            simp only [Metric.mem_closedBall, dist_zero_right]; linarith [(hbil u).2]
          have hAu₀_cb : A u₀ ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
            simp only [Metric.mem_closedBall, dist_zero_right]; linarith [(hbil u₀).2]
          have hΦu : Φ (Part4aEqualAreaAndDiv.eaChart d z U R u) = Part4aEqualAreaAndDiv.eaChart d z U R (A u) := by
            dsimp only [Φ]; rw [Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu_cb]
          have hΦu₀ : Φ (Part4aEqualAreaAndDiv.eaChart d z U R u₀) = Part4aEqualAreaAndDiv.eaChart d z U R (A u₀) := by
            dsimp only [Φ]; rw [Part4aEqualAreaAndDiv.eaChartInv_eaChart d hd z hUz hR_pos hu₀_cb]
          have hyx : ‖Φ (Part4aEqualAreaAndDiv.eaChart d z U R u) - x₀‖ ≤ t := by
            by_contra hgt; push Not at hgt; exact hyne (hψ_supp _ hgt)
          have hΦ_dist : ‖Part4aEqualAreaAndDiv.eaChart d z U R (A u) - Part4aEqualAreaAndDiv.eaChart d z U R (A u₀)‖ ≤ 2 * t := by
            rw [← hΦu, ← hΦu₀]
            have htri := norm_sub_le (Φ (Part4aEqualAreaAndDiv.eaChart d z U R u) - x₀)
              (Φ (Part4aEqualAreaAndDiv.eaChart d z U R u₀) - x₀)
            have hsub : Φ (Part4aEqualAreaAndDiv.eaChart d z U R u) - x₀ -
                (Φ (Part4aEqualAreaAndDiv.eaChart d z U R u₀) - x₀) =
                Φ (Part4aEqualAreaAndDiv.eaChart d z U R u) - Φ (Part4aEqualAreaAndDiv.eaChart d z U R u₀) := by abel
            rw [hsub] at htri; linarith
          have hb1 := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos hAu_cb hAu₀_cb).1
          have hb2 := (hbil (u - u₀)).1
          rw [map_sub] at hb2
          have hb3 := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos hu_cb hu₀_cb).2
          linarith)
      refine hbd.trans ?_
      rw [Real.mul_rpow (by norm_num) ht_pos.le]
      have hle : C_pf1 ≤ C_pf := le_trans (le_max_left _ _) (le_max_right _ _)
      calc C_E * ((2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * (C_comp * (B * (32 ^ m : ℝ)))) *
            ((32 : ℝ) ^ ((d : ℝ) - p) * t ^ ((d : ℝ) - p))
          = C_pf1 * C_E * B * t ^ ((d : ℝ) - p) := by ring
        _ ≤ C_pf * C_E * B * t ^ ((d : ℝ) - p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle hE_pre.2.1) hB) (by positivity)
    · -- Subcase B: `W < 4 * t`, use `y_c = R • z`, `r_loc = 4 * W ≤ 16 * t`
      push Not at hsmall
      have hRz_norm : ‖R • z‖ = R := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, hz, mul_one]
      have hbd := hloc_bound (R • z) (4 * W) (B * (16 ^ m : ℝ)) ψ hRz_norm
        (by rw [sub_self, norm_zero]; positivity) (by linarith) (by linarith) (by positivity) hψ_cd
        (fun j hj w => by
          have h1 := hψ_bd j hj w
          have ht_ge : (4 * W) / 16 ≤ t := by linarith
          have h2 : t ^ (-(j : ℝ)) ≤ ((4 * W) / 16) ^ (-(j : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) ht_ge (by simp)
          have h3 : ((4 * W) / 16) ^ (-(j : ℝ)) = (16 : ℝ) ^ (j : ℝ) * (4 * W) ^ (-(j : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 16), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16),
              inv_inv]; ring
          have h16j : (16 : ℝ) ^ (j : ℝ) ≤ (16 ^ m : ℝ) := by
            rw [Real.rpow_natCast]; exact pow_le_pow_right₀ (by norm_num) hj
          calc ‖iteratedFDeriv ℝ j ψ w‖ ≤ B * t ^ (-(j : ℝ)) := h1
            _ ≤ B * ((16 : ℝ) ^ (j : ℝ) * (4 * W) ^ (-(j : ℝ))) := by
                rw [← h3]; exact mul_le_mul_of_nonneg_left h2 hB
            _ = (B * (16 : ℝ) ^ (j : ℝ)) * (4 * W) ^ (-(j : ℝ)) := by ring
            _ ≤ (B * (16 ^ m : ℝ)) * (4 * W) ^ (-(j : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16j hB) (by positivity))
        (fun y hy _ => by linarith [hE_pre_2W y hy])
      refine hbd.trans ?_
      have hpow : (4 * W) ^ ((d : ℝ) - p) ≤ (16 * t) ^ ((d : ℝ) - p) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hdp_pos.le
      rw [Real.mul_rpow (by norm_num) ht_pos.le] at hpow
      have hle : C_pf2 ≤ C_pf := le_trans (le_max_right _ _) (le_max_right _ _)
      calc C_E * ((2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * (C_comp * (B * (16 ^ m : ℝ)))) *
            (4 * W) ^ ((d : ℝ) - p)
          ≤ C_E * ((2 ^ m : ℝ) * (C_rad * (2 ^ m : ℝ)) * (C_comp * (B * (16 ^ m : ℝ)))) *
            ((16 : ℝ) ^ ((d : ℝ) - p) * t ^ ((d : ℝ) - p)) :=
            mul_le_mul_of_nonneg_left hpow (by have := hE_pre.2.1; positivity)
        _ = C_pf2 * C_E * B * t ^ ((d : ℝ) - p) := by ring
        _ ≤ C_pf * C_E * B * t ^ ((d : ℝ) - p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hle hE_pre.2.1) hB) (by positivity)

/-- Removing a separated subset lying in a collar of ellipsoid boundaries preserves `HasClippedCount`. -/
theorem hasClippedCount_remove_collar {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp_hi : p < 1)
    {c_sep K_col : ℝ} (hc_sep : 0 < c_sep) (hK_col : 0 ≤ K_col) (K : ℕ) :
    ∃ C_col : ℝ, 0 < C_col ∧
      ∀ {N n₁ n₂ m : ℕ} (_ : 2 ≤ N) {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d}
        {C_E : ℝ} {E : Set (Amb d)}
        {z : Amb d} (_ : ‖z‖ = 1) {U : Ed d →ₗᵢ[ℝ] Amb d} (_ : ∀ u, ⟪U u, z⟫_ℝ = 0)
        {W : ℝ} (_ : 1 ≤ W)
        (_ : W ≤ (Part4aEqualAreaAndDiv.c_ea' d / 32) * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        (A : Fin K → (Ed d ≃L[ℝ] Ed d))
        (_ : ∀ k : Fin K, |LinearMap.det (A k).toLinearMap| = 1)
        (_ : ∀ k : Fin K, ∀ u : Ed d, (1 / 2) * ‖u‖ ≤ ‖A k u‖ ∧ ‖A k u‖ ≤ 2 * ‖u‖)
        (S_drop : Finset (Fin n₁)),
        let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        (∀ i ∈ S_drop, R • (pts₁ i : Amb d) ∈ E ∧
          ‖R • (pts₁ i : Amb d) - R • z‖ ≤ 2 * W ∧
          ‖Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d))‖ ≤ W ∧
          ∃ q : Fin (K + 1),
            |‖extEllipsoids A q (Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d)))‖ ^ 2 - W ^ 2| ≤
              K_col * W) →
        (∀ i ∈ S_drop, ∀ j ∈ S_drop, i ≠ j →
          c_sep ≤ ‖R • (pts₁ i : Amb d) - R • (pts₁ j : Amb d)‖) →
        (∃ e : {i : Fin n₁ // i ∉ S_drop ∧ R • (pts₁ i : Amb d) ∈ E} ≃
            {j : Fin n₂ // R • (pts₂ j : Amb d) ∈ E},
          ∀ i, pts₂ (e i).1 = pts₁ i.1) →
        HasClippedCount d N n₁ pts₁ p m C_E E →
        HasClippedCount d N n₂ pts₂ p m (C_E + C_col) E := by
  obtain ⟨C_ell, hC_ell, hell⟩ := ellipsoid_shell_packing_le hd
  set r0 : ℝ := min (c_sep / 2) 1
  have hr0_pos : 0 < r0 := lt_min (by positivity) one_pos
  have hr0_le1 : r0 ≤ 1 := min_le_right _ _
  set C_col : ℝ := ((K + 1 : ℕ) : ℝ) * C_ell * (1 + K_col / r0) * (4 / r0) ^ (d - 1)
  have hC_col_pos : 0 < C_col := by positivity
  refine ⟨C_col, hC_col_pos, fun {N n₁ n₂ m} hN {pts₁ pts₂ C_E E} {z} hz {U} hUz {W} hW1 hWR
      A hAdet hAbil S_drop => ?_⟩
  intro R hS_prop hS_sep ⟨e_bij, he_eq⟩ hE₁
  have hR_pos : 0 < R := scaleR_pos hN
  have hW_pos : 0 < W := by linarith
  have hc'_le_cea : Part4aEqualAreaAndDiv.c_ea' d ≤ Part4aEqualAreaAndDiv.c_ea d := by
    unfold Part4aEqualAreaAndDiv.c_ea'; linarith [Part4aEqualAreaAndDiv.c_ea_pos d hd]
  have hW_le_cea : W ≤ Part4aEqualAreaAndDiv.c_ea d * R := by
    have := Part4aEqualAreaAndDiv.c_ea'_pos d hd; nlinarith
  refine ⟨hE₁.1, by linarith [hE₁.2.1], fun x₀ t B ψ hx₀ ht1 ht3 hB hψ_cd hψ_supp hψ_bd => ?_⟩
  have hdiff : ptsEvalOn d N n₂ pts₂ E ψ =
      ptsEvalOn d N n₁ pts₁ E ψ - ∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d)) := by
    unfold ptsEvalOn; dsimp only
    have hsum2 : (∑ j : Fin n₂, E.indicator ψ (R • (pts₂ j : Amb d))) =
        ∑ i : Fin n₁, if i ∉ S_drop ∧ R • (pts₁ i : Amb d) ∈ E then ψ (R • (pts₁ i : Amb d)) else 0 := by
      have hsub1 : (∑ j : Fin n₂, E.indicator ψ (R • (pts₂ j : Amb d))) =
          ∑ j : {j : Fin n₂ // R • (pts₂ j : Amb d) ∈ E}, ψ (R • (pts₂ j.1 : Amb d)) :=
        sum_indicator_eq_sum_subtype E (fun j : Fin n₂ => R • (pts₂ j : Amb d)) ψ
      have hsub2 : (∑ i : Fin n₁, if i ∉ S_drop ∧ R • (pts₁ i : Amb d) ∈ E then ψ (R • (pts₁ i : Amb d)) else 0) =
          ∑ i : {i : Fin n₁ // i ∉ S_drop ∧ R • (pts₁ i : Amb d) ∈ E}, ψ (R • (pts₁ i.1 : Amb d)) := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin n₁ => i ∉ S_drop ∧ R • (pts₁ i : Amb d) ∈ E))
          (p := fun i => i ∉ S_drop ∧ R • (pts₁ i : Amb d) ∈ E) (fun i => by simp) (fun i => ψ (R • (pts₁ i : Amb d)))
      rw [hsub1, hsub2]
      exact (Fintype.sum_equiv e_bij.symm _ _ fun j => by
        have h1 := he_eq (e_bij.symm j)
        rw [Equiv.apply_symm_apply] at h1; rw [h1])
    have hsplit1 : (∑ i : Fin n₁, E.indicator ψ (R • (pts₁ i : Amb d))) =
        (∑ i : Fin n₁, if i ∉ S_drop ∧ R • (pts₁ i : Amb d) ∈ E then ψ (R • (pts₁ i : Amb d)) else 0) +
        ∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d)) := by
      have hS_sum : ∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d)) =
          ∑ i : Fin n₁, if i ∈ S_drop then ψ (R • (pts₁ i : Amb d)) else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp
      rw [hS_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S_drop
      · have hE := (hS_prop i hi).1
        rw [Set.indicator_of_mem hE]; simp [hi]
      · by_cases hE : R • (pts₁ i : Amb d) ∈ E
        · rw [Set.indicator_of_mem hE]; simp [hi, hE]
        · rw [Set.indicator_of_notMem hE]; simp [hi, hE]
    change (∑ j : Fin n₂, E.indicator ψ (R • (pts₂ j : Amb d))) -
        (N : ℝ) * ∫ y : S d, E.indicator ψ (R • (y : Amb d)) ∂(sigma d) =
      (∑ i : Fin n₁, E.indicator ψ (R • (pts₁ i : Amb d))) -
        (N : ℝ) * ∫ y : S d, E.indicator ψ (R • (y : Amb d)) ∂(sigma d) -
        ∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d))
    linarith
  rw [hdiff]
  -- Bound `|∑ i ∈ S_drop, ψ (R • pts₁ i)| ≤ C_col * B * t ^ (d - p)`
  set Sact : Finset (Fin n₁) := S_drop.filter (fun i => ‖R • (pts₁ i : Amb d) - x₀‖ ≤ t)
  have hsum_act : ∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d)) = ∑ i ∈ Sact, ψ (R • (pts₁ i : Amb d)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hle : ‖R • (pts₁ i : Amb d) - x₀‖ ≤ t
    · simp only [hle, ite_true]
    · push Not at hle; simp only [not_le.mpr hle, ite_false]; exact hψ_supp _ hle
  have hdrop_bd : |∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d))| ≤ C_col * B * t ^ ((d : ℝ) - p) := by
    rw [hsum_act]
    by_cases hne : Sact = ∅
    · rw [hne, Finset.sum_empty, abs_zero]; positivity
    · obtain ⟨ic, hic⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      let uOf : Fin n₁ → Ed d := fun i => Part4aEqualAreaAndDiv.eaChartInv d z U R (R • (pts₁ i : Amb d))
      have hS_u : ∀ i ∈ S_drop,
          uOf i ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) ∧
          Part4aEqualAreaAndDiv.eaChart d z U R (uOf i) = R • (pts₁ i : Amb d) := by
        intro i hi
        have hP := hS_prop i hi
        have hcb : uOf i ∈ Metric.closedBall (0 : Ed d) (Part4aEqualAreaAndDiv.c_ea d * R) := by
          simp only [Metric.mem_closedBall, dist_zero_right]; exact le_trans hP.2.2.1 hW_le_cea
        have hnorm : ‖R • (pts₁ i : Amb d)‖ = R := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
            show ‖(pts₁ i : Amb d)‖ = 1 by simp, mul_one]
        have hlt : ‖R • (pts₁ i : Amb d) - R • z‖ < Part4aEqualAreaAndDiv.c_ea' d * R := by
          have := Part4aEqualAreaAndDiv.c_ea'_pos d hd; linarith [hP.2.1]
        exact ⟨hcb, (Part4aEqualAreaAndDiv.eaChart_eaChartInv d hd hz hUz hR_pos hnorm hlt).1⟩
      have hic_drop : ic ∈ S_drop := (Finset.mem_filter.mp hic).1
      have hSact_inj : Set.InjOn uOf (Sact : Set (Fin n₁)) := by
        intro i hi j hj hij
        by_contra hne_ij
        have hsep := hS_sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne_ij
        have heq : R • (pts₁ i : Amb d) = R • (pts₁ j : Amb d) := by
          rw [← (hS_u i (Finset.mem_filter.mp hi).1).2, ← (hS_u j (Finset.mem_filter.mp hj).1).2, hij]
        rw [heq, sub_self, norm_zero] at hsep; linarith
      have hSact_sep : ∀ i ∈ Sact, ∀ j ∈ Sact, i ≠ j → r0 ≤ ‖uOf i - uOf j‖ := by
        intro i hi j hj hij
        have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos
          (hS_u i (Finset.mem_filter.mp hi).1).1 (hS_u j (Finset.mem_filter.mp hj).1).1).2
        rw [(hS_u i (Finset.mem_filter.mp hi).1).2, (hS_u j (Finset.mem_filter.mp hj).1).2] at hbil
        have hsep := hS_sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
        have : r0 ≤ c_sep / 2 := min_le_left _ _
        linarith
      have hSact_ball : ∀ i ∈ Sact, ‖uOf i - uOf ic‖ ≤ 4 * t := by
        intro i hi
        have hbil := (Part4aEqualAreaAndDiv.eaChart_bilipschitz d hd hz hUz hR_pos
          (hS_u i (Finset.mem_filter.mp hi).1).1 (hS_u ic hic_drop).1).1
        rw [(hS_u i (Finset.mem_filter.mp hi).1).2, (hS_u ic hic_drop).2] at hbil
        have htri := norm_sub_le (R • (pts₁ i : Amb d) - x₀) (R • (pts₁ ic : Amb d) - x₀)
        have hsub : R • (pts₁ i : Amb d) - x₀ - (R • (pts₁ ic : Amb d) - x₀) =
            R • (pts₁ i : Amb d) - R • (pts₁ ic : Amb d) := by abel
        rw [hsub] at htri
        linarith [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hic).2]
      have hcov_q : Sact ⊆ Finset.univ.biUnion (fun q : Fin (K + 1) =>
          Sact.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)) := by
        intro i hi
        obtain ⟨q, hq⟩ := (hS_prop i (Finset.mem_filter.mp hi).1).2.2.2
        exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, Finset.mem_filter.mpr ⟨hi, hq⟩⟩
      have hcard : (Sact.card : ℝ) ≤ C_col * t ^ ((d : ℝ) - 1) := by
        have hle : (Sact.card : ℝ) ≤ ∑ q : Fin (K + 1),
            ((Sact.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcov_q).trans Finset.card_biUnion_le
        refine hle.trans ?_
        have hq_bd : ∀ q : Fin (K + 1),
            ((Sact.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ) ≤
              C_ell * (1 + K_col / r0) * ((4 * t) / r0) ^ (d - 1) := by
          intro q
          set Iq := Sact.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)
          set Fq : Finset (Ed d) := Iq.image uOf
          have hceq : Iq.card = Fq.card :=
            (Finset.card_image_of_injOn (hSact_inj.mono (by intro i hi; exact (Finset.mem_filter.mp hi).1))).symm
          rw [hceq]
          refine hell (extEllipsoids A q) (extEllipsoids_det_one hAdet q) (extEllipsoids_bilip hAbil q)
            (uOf ic) W (4 * t) r0 (K_col / r0) Fq hW_pos (by linarith) hr0_pos (by linarith) (by positivity) ?_ ?_
          · intro u hu
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
            have hi' := Finset.mem_filter.mp hi
            have hcancel : (K_col / r0) * W * r0 = K_col * W := by field_simp [hr0_pos.ne']
            exact ⟨hSact_ball i hi'.1, by rw [hcancel]; exact hi'.2⟩
          · intro u hu v hv huv
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
            exact hSact_sep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
              (fun hij => huv (congr_arg uOf hij))
        calc ∑ q : Fin (K + 1),
              ((Sact.filter (fun i => |‖extEllipsoids A q (uOf i)‖ ^ 2 - W ^ 2| ≤ K_col * W)).card : ℝ)
            ≤ ∑ _q : Fin (K + 1), (C_ell * (1 + K_col / r0) * ((4 * t) / r0) ^ (d - 1)) :=
              Finset.sum_le_sum fun q _ => hq_bd q
          _ = ((K + 1 : ℕ) : ℝ) * (C_ell * (1 + K_col / r0) * ((4 * t) / r0) ^ (d - 1)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ = C_col * t ^ ((d : ℝ) - 1) := by
              have hdiv : (4 * t) / r0 = (4 / r0) * t := by ring
              have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega), Nat.cast_one]
              rw [hdiv, mul_pow, ← Real.rpow_natCast t (d - 1), hd1]; ring
      have hψ0 : ∀ i : Fin n₁, |ψ (R • (pts₁ i : Amb d))| ≤ B := fun i => by
        have := hψ_bd 0 (Nat.zero_le _) (R • (pts₁ i : Amb d))
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
      have ht_exp : t ^ ((d : ℝ) - 1) ≤ t ^ ((d : ℝ) - p) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      calc |∑ i ∈ Sact, ψ (R • (pts₁ i : Amb d))|
          ≤ ∑ i ∈ Sact, |ψ (R • (pts₁ i : Amb d))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Sact, B := Finset.sum_le_sum fun i _ => hψ0 i
        _ = (Sact.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_col * t ^ ((d : ℝ) - 1)) * B := mul_le_mul_of_nonneg_right hcard hB
        _ = C_col * B * t ^ ((d : ℝ) - 1) := by ring
        _ ≤ C_col * B * t ^ ((d : ℝ) - p) := mul_le_mul_of_nonneg_left ht_exp (by positivity)
  have h1 := hE₁.2.2 x₀ t B ψ hx₀ ht1 ht3 hB hψ_cd hψ_supp hψ_bd
  calc |ptsEvalOn d N n₁ pts₁ E ψ - ∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d))|
      ≤ |ptsEvalOn d N n₁ pts₁ E ψ| + |∑ i ∈ S_drop, ψ (R • (pts₁ i : Amb d))| := abs_sub _ _
    _ ≤ C_E * B * t ^ ((d : ℝ) - p) + C_col * B * t ^ ((d : ℝ) - p) := by linarith
    _ = (C_E + C_col) * B * t ^ ((d : ℝ) - p) := by ring

/-- Disjoint union of two clipped-count sets preserves `HasClippedCount`. -/
lemma hasClippedCount_union_disjoint {d N n₁ n₂ n m : ℕ}
    {pts₁ : Fin n₁ → S d} {pts₂ : Fin n₂ → S d} {pts : Fin n → S d}
    {p C₁ C₂ : ℝ} {E₁ E₂ : Set (Amb d)}
    (hdisj : Disjoint E₁ E₂)
    (h1 : HasClippedCount d N n₁ pts₁ p m C₁ E₁)
    (h2 : HasClippedCount d N n₂ pts₂ p m C₂ E₂)
    (heq : ∃ e : ({i : Fin n₁ // (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₁ i : Amb d) ∈ E₁} ⊕
        {j : Fin n₂ // (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts₂ j : Amb d) ∈ E₂}) ≃
        {k : Fin n // (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (pts k : Amb d) ∈ E₁ ∪ E₂},
      (∀ i, pts (e (Sum.inl i)).1 = pts₁ i.1) ∧ (∀ j, pts (e (Sum.inr j)).1 = pts₂ j.1)) :
    HasClippedCount d N n pts p m (C₁ + C₂) (E₁ ∪ E₂) := by
  set R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  obtain ⟨e_bij, he1, he2⟩ := heq
  refine ⟨h1.1.union h2.1, by linarith [h1.2.1, h2.2.1],
    fun x₀ t B ψ hx₀ ht1 ht3 hB hψ_cd hψ_supp hψ_bd => ?_⟩
  have heval_add : ptsEvalOn d N n pts (E₁ ∪ E₂) ψ =
      ptsEvalOn d N n₁ pts₁ E₁ ψ + ptsEvalOn d N n₂ pts₂ E₂ ψ := by
    unfold ptsEvalOn; dsimp only
    have hsum : (∑ k : Fin n, (E₁ ∪ E₂).indicator ψ (R • (pts k : Amb d))) =
        (∑ i : Fin n₁, E₁.indicator ψ (R • (pts₁ i : Amb d))) +
        (∑ j : Fin n₂, E₂.indicator ψ (R • (pts₂ j : Amb d))) := by
      rw [sum_indicator_eq_sum_subtype (E₁ ∪ E₂) (fun k : Fin n => R • (pts k : Amb d)) ψ,
        sum_indicator_eq_sum_subtype E₁ (fun i : Fin n₁ => R • (pts₁ i : Amb d)) ψ,
        sum_indicator_eq_sum_subtype E₂ (fun j : Fin n₂ => R • (pts₂ j : Amb d)) ψ]
      let fSum : ({i : Fin n₁ // R • (pts₁ i : Amb d) ∈ E₁} ⊕
          {j : Fin n₂ // R • (pts₂ j : Amb d) ∈ E₂}) → ℝ :=
        Sum.elim (fun i => ψ (R • (pts₁ i.1 : Amb d))) (fun j => ψ (R • (pts₂ j.1 : Amb d)))
      rw [show (∑ i : {i : Fin n₁ // R • (pts₁ i : Amb d) ∈ E₁}, ψ (R • (pts₁ i.1 : Amb d))) +
            (∑ j : {j : Fin n₂ // R • (pts₂ j : Amb d) ∈ E₂}, ψ (R • (pts₂ j.1 : Amb d))) =
          ∑ x, fSum x from (Fintype.sum_sum_type fSum).symm]
      have hfeq := Fintype.sum_equiv e_bij.symm (fun k => ψ (R • (pts k.1 : Amb d))) fSum fun k => by
        cases h : e_bij.symm k with
        | inl i =>
          have hi := he1 i; rw [← h, Equiv.apply_symm_apply] at hi; simp [fSum, hi]
        | inr j =>
          have hj := he2 j; rw [← h, Equiv.apply_symm_apply] at hj; simp [fSum, hj]
      convert hfeq
    have hint : ∫ y : S d, (E₁ ∪ E₂).indicator ψ (R • (y : Amb d)) ∂(sigma d) =
        (∫ y : S d, E₁.indicator ψ (R • (y : Amb d)) ∂(sigma d)) +
        (∫ y : S d, E₂.indicator ψ (R • (y : Amb d)) ∂(sigma d)) := by
      have hpt : (fun y : S d => (E₁ ∪ E₂).indicator ψ (R • (y : Amb d))) =
          fun y : S d => E₁.indicator ψ (R • (y : Amb d)) + E₂.indicator ψ (R • (y : Amb d)) :=
        funext fun y => congr_fun (Set.indicator_union_of_disjoint hdisj ψ) _
      rw [hpt, integral_add (integrable_ite_sigma (N := N) h1.1 hψ_cd.continuous)
        (integrable_ite_sigma (N := N) h2.1 hψ_cd.continuous)]
    change (∑ k : Fin n, (E₁ ∪ E₂).indicator ψ (R • (pts k : Amb d))) -
        (N : ℝ) * ∫ y : S d, (E₁ ∪ E₂).indicator ψ (R • (y : Amb d)) ∂(sigma d) = _
    rw [hsum, hint]; ring
  rw [heval_add]
  have ha := h1.2.2 x₀ t B ψ hx₀ ht1 ht3 hB hψ_cd hψ_supp hψ_bd
  have hb := h2.2.2 x₀ t B ψ hx₀ ht1 ht3 hB hψ_cd hψ_supp hψ_bd
  calc |ptsEvalOn d N n₁ pts₁ E₁ ψ + ptsEvalOn d N n₂ pts₂ E₂ ψ|
      ≤ |ptsEvalOn d N n₁ pts₁ E₁ ψ| + |ptsEvalOn d N n₂ pts₂ E₂ ψ| := abs_add_le _ _
    _ ≤ C₁ * B * t ^ ((d : ℝ) - p) + C₂ * B * t ^ ((d : ℝ) - p) := by linarith
    _ = (C₁ + C₂) * B * t ^ ((d : ℝ) - p) := by ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedEnergy
