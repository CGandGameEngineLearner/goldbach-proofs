import Mathlib
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part4bClippedCore

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal ENNReal ContDiff
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1aSphereArea
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part2aMinimizerAndEquidist
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part3dSepAndInitialCount

namespace Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aFirstVar

private lemma continuous_sum_aux {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sigma_singleton_zero {d : ℕ} (hd : 2 ≤ d) (a : S d) :
    sigma d ({a} : Set (S d)) = 0 := by
  have heq : ({a} : Set (S d)) = {y : S d | ‖(y : Amb d) - (a : Amb d)‖ ≤ 0} := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, norm_le_zero_iff, sub_eq_zero,
      Subtype.ext_iff]
  rw [heq, sigma_closedBall_eq_capArea hd a le_rfl (by norm_num)]
  have hcap0 : capArea d 0 = 0 := by unfold capArea; exact intervalIntegral.integral_same
  rw [hcap0, zero_div, ENNReal.ofReal_zero]

private lemma surfMeasure_singleton_zero {d : ℕ} (hd : 2 ≤ d) (a : S d) :
    surfMeasure d ({a} : Set (S d)) = 0 := by
  have hsig := sigma_singleton_zero hd a
  simp only [sigma, smul_apply, smul_eq_mul] at hsig
  exact (mul_eq_zero.mp hsig).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

private lemma continuous_sphereDiv_on_sphere {d : ℕ} {R : ℝ} {v : Amb d → Amb d}
    (hv : ContDiff ℝ 1 v) :
    Continuous (fun y : S d => sphereDiv R v (R • (y : Amb d))) := by
  unfold sphereDiv ambDiv
  have hRy : Continuous fun y : S d => R • (y : Amb d) :=
    (continuous_const (y := R)).smul continuous_subtype_val
  have h1 : Continuous fun y : S d =>
      ∑ i : Fin (d + 1), (fderiv ℝ (fun x : Amb d => (v x).ofLp i) (R • (y : Amb d)))
        (EuclideanSpace.single i (1 : ℝ)) :=
    continuous_sum_aux Finset.univ fun i _ =>
      ((((EuclideanSpace.proj i : Amb d →L[ℝ] ℝ).contDiff.comp hv).continuous_fderiv
        (by simp)).comp hRy).clm_apply (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
  have h2 : Continuous fun y : S d =>
      R ^ (-2 : ℤ) * ⟪(fderiv ℝ v (R • (y : Amb d))) (R • (y : Amb d)), R • (y : Amb d)⟫ :=
    (continuous_const (y := R ^ (-2 : ℤ))).mul
      ((((hv.continuous_fderiv (by simp)).comp hRy).clm_apply hRy).inner hRy)
  exact h1.sub h2

/-! ### 1. Exact First Variation Identity §15 (19) -/

/-- Smooth unit-sphere curve `γ(t) = (1 + t^2 ‖w‖^2)^(-1/2) (a + t w)` for `a ∈ S d`, `w ⊥ a`. -/
private noncomputable def sphereCurve {d : ℕ} (a : S d) (w : Amb d) (t : ℝ) : Amb d :=
  (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)) • ((a : Amb d) + t • w)

private lemma sphereCurve_norm {d : ℕ} (a : S d) {w : Amb d} (hw : ⟪w, (a : Amb d)⟫ = 0) (t : ℝ) :
    ‖sphereCurve a w t‖ = 1 := by
  unfold sphereCurve
  have hden : 0 < 1 + t ^ 2 * ‖w‖ ^ 2 := by positivity
  have hsq : ‖(a : Amb d) + t • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm w (a : Amb d), hw, mul_zero, mul_zero, add_zero]
    have ha : ‖(a : Amb d)‖ = 1 := by simp
    rw [ha, one_pow]
  have hnorm_a : ‖(a : Amb d) + t • w‖ = (1 + t ^ 2 * ‖w‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hden.le _), hnorm_a,
    ← Real.rpow_add hden]
  norm_num

private lemma sphereCurve_zero {d : ℕ} (a : S d) (w : Amb d) : sphereCurve a w 0 = (a : Amb d) := by
  simp [sphereCurve]

private lemma sphereCurve_hasDerivAt_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a w : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (1 + u ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)) • (a + u • w))
      ((-(t * ‖w‖ ^ 2 * (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(3 / 2 : ℝ)))) • (a + t • w) +
        (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)) • w) t := by
  have hden : 0 < 1 + t ^ 2 * ‖w‖ ^ 2 := by positivity
  have hbase : HasDerivAt (fun u : ℝ => 1 + u ^ 2 * ‖w‖ ^ 2) (2 * t * ‖w‖ ^ 2) t := by
    have h1 := ((hasDerivAt_pow 2 t).mul_const (‖w‖ ^ 2)).const_add (1 : ℝ)
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat]; ring
  have hsc : HasDerivAt (fun u : ℝ => (1 + u ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)))
      (-(t * ‖w‖ ^ 2 * (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(3 / 2 : ℝ)))) t := by
    refine (hbase.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hden.ne')).congr_deriv ?_
    have h32 : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [h32]; ring
  have hvec : HasDerivAt (fun u : ℝ => a + u • w) w t := by
    have h1 := ((hasDerivAt_id t).smul_const w).const_add a
    rwa [one_smul] at h1
  exact (hsc.smul hvec).congr_deriv (add_comm _ _)

private lemma sphereCurve_hasDerivAt {d : ℕ} (a : S d) (w : Amb d) (t : ℝ) :
    HasDerivAt (sphereCurve a w)
      ((-(t * ‖w‖ ^ 2 * (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(3 / 2 : ℝ)))) • ((a : Amb d) + t • w) +
        (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)) • w) t :=
  sphereCurve_hasDerivAt_aux (a : Amb d) w t

private lemma sphereCurve_hasDerivAt_zero {d : ℕ} (a : S d) (w : Amb d) :
    HasDerivAt (sphereCurve a w) w 0 := by
  refine (sphereCurve_hasDerivAt a w 0).congr_deriv ?_
  simp

/-- Pure particle-particle term of the first variation vanishes by minimizer stationarity. -/
private lemma particle_term_zero {d N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    {x : Fin N → S d} (hmin : IsMinimizer d s N x)
    {v : Amb d → Amb d}
    (hv_tan : ∀ y : S d, ⟪v ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)), (y : Amb d)⟫ = 0) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    ∑ i : Fin N, ∑ j : Fin N,
      (if i = j then (0 : ℝ) else
        -s * ‖R • (x i : Amb d) - R • (x j : Amb d)‖ ^ (-s - 2) *
          ⟪v (R • (x i : Amb d)) - v (R • (x j : Amb d)), R • (x i : Amb d) - R • (x j : Amb d)⟫) = 0 := by
  intro R
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  let w : Fin N → Amb d := fun i => v (R • (x i : Amb d))
  have hw_tan : ∀ i : Fin N, ⟪w i, (x i : Amb d)⟫ = 0 := fun i => hv_tan (x i)
  let γ : Fin N → ℝ → Amb d := fun i t => sphereCurve (x i) (w i) t
  let γS : ℝ → Fin N → S d := fun t i =>
    ⟨γ i t, by rw [Metric.mem_sphere, dist_zero_right]; exact sphereCurve_norm (x i) (hw_tan i) t⟩
  have hγ_cont : ∀ i : Fin N, Continuous (γ i) := fun i =>
    continuous_iff_continuousAt.mpr fun t => (sphereCurve_hasDerivAt (x i) (w i) t).continuousAt
  -- For small |t|, γS t is injective because x is injective and Fin N is finite
  have hinj_ev : ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (γS t) := by
    have hpair : ∀ p : Fin N × Fin N, p.1 ≠ p.2 → ∀ᶠ t in 𝓝 (0 : ℝ), γ p.1 t ≠ γ p.2 t := by
      intro p hp
      have hne0 : γ p.1 0 ≠ γ p.2 0 := by
        dsimp only [γ]
        rw [sphereCurve_zero, sphereCurve_zero]
        exact fun h => hp (hmin.1 (Subtype.ext h))
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ p.1 t - γ p.2 t ≠ 0 :=
        ((isOpen_ne (x := (0 : Amb d))).preimage ((hγ_cont p.1).sub (hγ_cont p.2))).mem_nhds
          (sub_ne_zero.mpr hne0)
      exact hmem.mono fun _ ht => sub_ne_zero.mp ht
    let offDiag : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ offDiag, γ p.1 t ≠ γ p.2 t :=
      Filter.eventually_all_finset offDiag |>.mpr fun p hp =>
        hpair p (Finset.mem_filter.mp hp).2
    refine hall.mono fun t ht i j hij => ?_
    by_contra hne
    have hmem : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    exact ht (i, j) hmem (congrArg Subtype.val hij)
  let E : ℝ → ℝ := fun t =>
    ∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else ‖γ i t - γ j t‖ ^ (-s)
  have hmin0 : IsLocalMin E 0 := by
    filter_upwards [hinj_ev] with t ht
    change E 0 ≤ E t
    have hE0 : E 0 = ∑ i : Fin N, ∑ j : Fin N,
        if i = j then (0 : ℝ) else ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s) := by
      dsimp only [E]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs; rfl; simp [γ, sphereCurve_zero]
    rw [hE0]
    exact hmin.2 (γS t) ht
  -- Derivative of E at t = 0
  have hterm_deriv : ∀ i j : Fin N,
      HasDerivAt (fun t : ℝ => if i = j then (0 : ℝ) else ‖γ i t - γ j t‖ ^ (-s))
        (if i = j then (0 : ℝ) else
          -s * ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s - 2) *
            ⟪w i - w j, (x i : Amb d) - (x j : Amb d)⟫) 0 := by
    intro i j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact hasDerivAt_const 0 0
    · simp only [hij, ↓reduceIte]
      have hne : (x i : Amb d) - (x j : Amb d) ≠ 0 :=
        sub_ne_zero.mpr fun h => hij (hmin.1 (Subtype.ext h))
      have hpos : 0 < ‖(x i : Amb d) - (x j : Amb d)‖ := norm_pos_iff.mpr hne
      have hsub : HasDerivAt (fun t : ℝ => γ i t - γ j t) (w i - w j) 0 :=
        (sphereCurve_hasDerivAt_zero (x i) (w i)).sub (sphereCurve_hasDerivAt_zero (x j) (w j))
      have hnsq : HasDerivAt (fun t : ℝ => ‖γ i t - γ j t‖ ^ 2)
          (2 * ⟪(x i : Amb d) - (x j : Amb d), w i - w j⟫) 0 := by
        have h1 := hsub.inner ℝ hsub
        have heq : (fun t : ℝ => ‖γ i t - γ j t‖ ^ 2) = fun t => ⟪γ i t - γ j t, γ i t - γ j t⟫ :=
          funext fun t => (real_inner_self_eq_norm_sq _).symm
        rw [heq]
        refine h1.congr_deriv ?_
        simp only [γ, sphereCurve_zero, real_inner_comm (w i - w j)]
        ring
      have hpos0 : 0 < ‖γ i 0 - γ j 0‖ := by simpa [γ, sphereCurve_zero] using hpos
      have hrp := hnsq.rpow_const (p := -s / 2) (Or.inl (pow_pos hpos0 2).ne')
      have heq_f : (fun t : ℝ => ‖γ i t - γ j t‖ ^ (-s)) =
          fun t : ℝ => (‖γ i t - γ j t‖ ^ 2) ^ (-s / 2) := funext fun t => by
        rw [← Real.rpow_natCast ‖γ i t - γ j t‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [heq_f]
      refine hrp.congr_deriv ?_
      simp only [γ, sphereCurve_zero]
      have hpow : (‖(x i : Amb d) - (x j : Amb d)‖ ^ 2) ^ (-s / 2 - 1) =
          ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s - 2) := by
        rw [← Real.rpow_natCast ‖(x i : Amb d) - (x j : Amb d)‖ 2, ← Real.rpow_mul hpos.le]
        congr 1; ring
      rw [hpow, real_inner_comm (w i - w j)]
      ring
  have hE_deriv : HasDerivAt E
      (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else
        -s * ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s - 2) *
          ⟪w i - w j, (x i : Amb d) - (x j : Amb d)⟫) 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm_deriv i j
  have hzero_unit : ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else
      -s * ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s - 2) *
        ⟪w i - w j, (x i : Amb d) - (x j : Amb d)⟫) = 0 :=
    hmin0.hasDerivAt_eq_zero hE_deriv
  have hscale : ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else
        -s * ‖R • (x i : Amb d) - R • (x j : Amb d)‖ ^ (-s - 2) *
          ⟪w i - w j, R • (x i : Amb d) - R • (x j : Amb d)⟫) =
      R ^ (-s - 1) * ∑ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else
        -s * ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s - 2) *
          ⟪w i - w j, (x i : Amb d) - (x j : Amb d)⟫) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le,
        Real.mul_rpow hR.le (norm_nonneg _), real_inner_smul_right]
      have hRexp : R ^ (-s - 2) * R = R ^ (-s - 1) := by
        rw [show (-s - 1 : ℝ) = (-s - 2) + 1 by ring, Real.rpow_add hR, Real.rpow_one]
      calc -s * (R ^ (-s - 2) * ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s - 2)) *
            (R * ⟪w i - w j, (x i : Amb d) - (x j : Amb d)⟫)
          = (R ^ (-s - 2) * R) * (-s * ‖(x i : Amb d) - (x j : Amb d)‖ ^ (-s - 2) *
              ⟪w i - w j, (x i : Amb d) - (x j : Amb d)⟫) := by ring
        _ = _ := by rw [hRexp]
  rw [hscale, hzero_unit, mul_zero]

/-- Rotational invariance of the regularized uniform sphere potential implies its tangential
directional derivative at every `a ∈ S d` vanishes. -/
private lemma uniform_tangent_grad_zero {d : ℕ} {s R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (a : S d) {w : Amb d} (hw : ⟪w, (a : Amb d)⟫ = 0) :
    ∫ y : S d, -s * (‖R • (a : Amb d) - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
      ⟪w, R • (a : Amb d) - R • (y : Amb d)⟫ ∂(sigma d) = 0 := by
  let F : ℝ → S d → ℝ := fun t y =>
    (‖R • sphereCurve a w t - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2)
  let γ' : ℝ → Amb d := fun t =>
    (-(t * ‖w‖ ^ 2 * (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(3 / 2 : ℝ)))) • ((a : Amb d) + t • w) +
      (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)) • w
  let F' : ℝ → S d → ℝ := fun t y =>
    -s * (‖R • sphereCurve a w t - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
      ⟪R • γ' t, R • sphereCurve a w t - R • (y : Amb d)⟫
  -- First, Φ(t) = ∫ y, F t y ∂(sigma d) is constant in t by rotational invariance
  have hconst : ∀ t : ℝ, (∫ y : S d, F t y ∂(sigma d)) = ∫ y : S d, F 0 y ∂(sigma d) := by
    intro t
    let atS : S d := ⟨sphereCurve a w t, by
      rw [Metric.mem_sphere, dist_zero_right]; exact sphereCurve_norm a hw t⟩
    obtain ⟨Q, hQa⟩ := exists_isometry_map_eq a atS
    have hmp := measurePreserving_sigma_of_isometry (d := d) Q
    have hrew : ∫ y : S d, F t y ∂(sigma d) =
        ∫ y : S d, F t (sphereEquivOfIsometry Q y) ∂(sigma d) := by
      have hme : MeasurableEmbedding (sphereEquivOfIsometry Q) :=
        ⟨(sphereEquivOfIsometry Q).injective, measurable_sphereEquivOfIsometry Q, fun s hs => by
          rw [Equiv.image_eq_preimage_symm]
          exact measurable_sphereEquivOfIsometry Q.symm hs⟩
      exact (hmp.integral_comp hme (F t)).symm
    rw [hrew]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hQa_val : Q (a : Amb d) = sphereCurve a w t := hQa
    have hnorm_eq : ‖R • sphereCurve a w t - R • Q (y : Amb d)‖ =
        ‖R • sphereCurve a w 0 - R • (y : Amb d)‖ := by
      rw [sphereCurve_zero, ← hQa_val, ← smul_sub, ← smul_sub, ← map_sub Q,
        norm_smul, norm_smul, Q.norm_map]
    change (‖R • sphereCurve a w t - R • Q (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2) =
      (‖R • sphereCurve a w 0 - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2)
    rw [hnorm_eq]
  have hderiv0 : HasDerivAt (fun t : ℝ => ∫ y : S d, F t y ∂(sigma d)) 0 0 := by
    have heq : (fun t : ℝ => ∫ y : S d, F t y ∂(sigma d)) = fun _ => ∫ y : S d, F 0 y ∂(sigma d) :=
      funext hconst
    rw [heq]; exact hasDerivAt_const 0 _
  -- Second, differentiate under the integral sign on ball 0 1
  have hF_diff : ∀ y : S d, ∀ t : ℝ, HasDerivAt (fun u => F u y) (F' t y) t := by
    intro y t
    have hγt := (sphereCurve_hasDerivAt a w t).const_smul R
    have hsub := hγt.sub_const (R • (y : Amb d))
    have hnsq : HasDerivAt (fun u : ℝ => ‖R • sphereCurve a w u - R • (y : Amb d)‖ ^ 2 + ε ^ 2)
        (2 * ⟪R • sphereCurve a w t - R • (y : Amb d), R • γ' t⟫) t := by
      have h1 := (hsub.inner ℝ hsub).add_const (ε ^ 2)
      have heq : (fun u : ℝ => ‖R • sphereCurve a w u - R • (y : Amb d)‖ ^ 2 + ε ^ 2) =
          fun u => ⟪R • sphereCurve a w u - R • (y : Amb d),
            R • sphereCurve a w u - R • (y : Amb d)⟫ + ε ^ 2 :=
        funext fun u => by rw [real_inner_self_eq_norm_sq]
      rw [heq]
      refine h1.congr_deriv ?_
      change ⟪R • sphereCurve a w t - R • (y : Amb d), R • γ' t⟫ +
          ⟪R • γ' t, R • sphereCurve a w t - R • (y : Amb d)⟫ =
        2 * ⟪R • sphereCurve a w t - R • (y : Amb d), R • γ' t⟫
      rw [real_inner_comm (R • sphereCurve a w t - R • (y : Amb d)) (R • γ' t)]; ring
    have hden : 0 < ‖R • sphereCurve a w t - R • (y : Amb d)‖ ^ 2 + ε ^ 2 := by positivity
    refine (hnsq.rpow_const (p := -s / 2) (Or.inl hden.ne')).congr_deriv ?_
    dsimp only [F']
    rw [real_inner_comm (R • γ' t) (R • sphereCurve a w t - R • (y : Amb d))]; ring
  -- Uniform bound on ‖F' t y‖ for t ∈ ball 0 1
  let M_γ : ℝ := ‖w‖ ^ 2 * (1 + ‖w‖) + ‖w‖
  let M_rp : ℝ := max ((ε ^ 2) ^ (-s / 2 - 1)) (((2 * R) ^ 2 + ε ^ 2) ^ (-s / 2 - 1))
  let M_bd : ℝ := |s| * M_rp * (R * M_γ * (2 * R))
  have hF'_bd : ∀ y : S d, ∀ t ∈ Metric.ball (0 : ℝ) 1, ‖F' t y‖ ≤ M_bd := by
    intro y t ht
    have ht1 : |t| ≤ 1 := by simpa [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp ht).le
    have hden_ge : 1 ≤ 1 + t ^ 2 * ‖w‖ ^ 2 := by
      have hnn : 0 ≤ t ^ 2 * ‖w‖ ^ 2 := by positivity
      linarith
    have hγ'_le : ‖γ' t‖ ≤ M_γ := by
      have h1 : |(1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(3 / 2 : ℝ))| ≤ 1 := by
        rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hden_ge (by norm_num)
      have h2 : |(1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ))| ≤ 1 := by
        rw [abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
        exact Real.rpow_le_one_of_one_le_of_nonpos hden_ge (by norm_num)
      have h3 : ‖(a : Amb d) + t • w‖ ≤ 1 + ‖w‖ := by
        have ha : ‖(a : Amb d)‖ = 1 := by simp
        calc ‖(a : Amb d) + t • w‖ ≤ ‖(a : Amb d)‖ + ‖t • w‖ := norm_add_le _ _
          _ = 1 + |t| * ‖w‖ := by rw [ha, norm_smul, Real.norm_eq_abs]
          _ ≤ 1 + 1 * ‖w‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right ht1 (norm_nonneg _))
          _ = 1 + ‖w‖ := by ring
      have h4 : ‖(-(t * ‖w‖ ^ 2 * (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(3 / 2 : ℝ)))) • ((a : Amb d) + t • w)‖ ≤
          ‖w‖ ^ 2 * (1 + ‖w‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
        have hcoef : |t| * ‖w‖ ^ 2 * |(1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(3 / 2 : ℝ))| ≤ ‖w‖ ^ 2 := by
          calc |t| * ‖w‖ ^ 2 * |(1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(3 / 2 : ℝ))|
              ≤ 1 * ‖w‖ ^ 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_right ht1 (sq_nonneg _))
                h1 (abs_nonneg _) (by positivity)
            _ = ‖w‖ ^ 2 := by ring
        exact mul_le_mul hcoef h3 (norm_nonneg _) (sq_nonneg _)
      have h5 : ‖(1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)) • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) h2
      calc ‖γ' t‖ ≤ ‖(-(t * ‖w‖ ^ 2 * (1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(3 / 2 : ℝ)))) • ((a : Amb d) + t • w)‖ +
              ‖(1 + t ^ 2 * ‖w‖ ^ 2) ^ (-(1 / 2 : ℝ)) • w‖ := norm_add_le _ _
        _ ≤ ‖w‖ ^ 2 * (1 + ‖w‖) + ‖w‖ := add_le_add h4 h5
    have hdiff_le : ‖R • sphereCurve a w t - R • (y : Amb d)‖ ≤ 2 * R := by
      have hy1 : ‖(y : Amb d)‖ = 1 := by simp
      calc ‖R • sphereCurve a w t - R • (y : Amb d)‖
          ≤ ‖R • sphereCurve a w t‖ + ‖R • (y : Amb d)‖ := norm_sub_le _ _
        _ = R * 1 + R * 1 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hR.le, sphereCurve_norm a hw t, hy1]
        _ = 2 * R := by ring
    have hrp_le : (‖R • sphereCurve a w t - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) ≤ M_rp := by
      have hlo : ε ^ 2 ≤ ‖R • sphereCurve a w t - R • (y : Amb d)‖ ^ 2 + ε ^ 2 := by
        linarith [sq_nonneg ‖R • sphereCurve a w t - R • (y : Amb d)‖]
      have hhi : ‖R • sphereCurve a w t - R • (y : Amb d)‖ ^ 2 + ε ^ 2 ≤ (2 * R) ^ 2 + ε ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2; linarith
      by_cases hexp : -s / 2 - 1 ≤ 0
      · exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hε) hlo hexp).trans (le_max_left _ _)
      · push Not at hexp
        exact (Real.rpow_le_rpow (by positivity) hhi hexp.le).trans (le_max_right _ _)
    have hden_pos : 0 < ‖R • sphereCurve a w t - R • (y : Amb d)‖ ^ 2 + ε ^ 2 := by positivity
    rw [Real.norm_eq_abs]
    dsimp only [F']
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hden_pos _)]
    have hinn : |⟪R • γ' t, R • sphereCurve a w t - R • (y : Amb d)⟫| ≤ R * M_γ * (2 * R) := by
      calc |⟪R • γ' t, R • sphereCurve a w t - R • (y : Amb d)⟫|
          ≤ ‖R • γ' t‖ * ‖R • sphereCurve a w t - R • (y : Amb d)‖ := abs_real_inner_le_norm _ _
        _ = (R * ‖γ' t‖) * ‖R • sphereCurve a w t - R • (y : Amb d)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hR.le]
        _ ≤ (R * M_γ) * (2 * R) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hγ'_le hR.le) hdiff_le (norm_nonneg _) (by positivity)
    have h1 : |s| * (‖R • sphereCurve a w t - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) ≤ |s| * M_rp :=
      mul_le_mul_of_nonneg_left hrp_le (abs_nonneg s)
    exact mul_le_mul h1 hinn (abs_nonneg _) (mul_nonneg (abs_nonneg s)
      (le_trans (Real.rpow_nonneg (sq_nonneg ε) _) (le_max_left _ _)))
  have hF_cont : ∀ t : ℝ, Continuous (F t) := fun t => by
    have hRy : Continuous fun y : S d => R • (y : Amb d) :=
      (continuous_const (y := R)).smul continuous_subtype_val
    exact ((((continuous_const (y := R • sphereCurve a w t)).sub hRy).norm.pow 2).add
      (continuous_const (y := ε ^ 2))).rpow_const fun _ => Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; positivity)
  have hF'_cont : Continuous (F' 0) := by
    have hRy : Continuous fun y : S d => R • (y : Amb d) :=
      (continuous_const (y := R)).smul continuous_subtype_val
    have hrp : Continuous fun y : S d =>
        (‖R • sphereCurve a w 0 - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) :=
      ((((continuous_const (y := R • sphereCurve a w 0)).sub hRy).norm.pow 2).add
        (continuous_const (y := ε ^ 2))).rpow_const fun _ => Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; positivity)
    exact ((continuous_const (y := -s)).mul hrp).mul
      ((continuous_const (y := R • γ' 0)).inner
        ((continuous_const (y := R • sphereCurve a w 0)).sub hRy))
  have hdiff_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sigma d)
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall fun t => (hF_cont t).aestronglyMeasurable)
    ((hF_cont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF'_cont.aestronglyMeasurable
    (ae_of_all _ hF'_bd) (integrable_const M_bd)
    (ae_of_all _ fun y t _ => hF_diff y t)).2
  have heq0 : ∫ y : S d, F' 0 y ∂(sigma d) = 0 := hdiff_int.unique hderiv0
  have hF'0_eq : ∀ y : S d, F' 0 y = R * (-s * (‖R • (a : Amb d) - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
      ⟪w, R • (a : Amb d) - R • (y : Amb d)⟫) := fun y => by
    dsimp only [F', γ']
    rw [sphereCurve_zero]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add, add_zero, neg_zero, zero_smul,
      Real.one_rpow, one_smul, real_inner_smul_left]
    ring
  simp_rw [hF'0_eq, integral_const_mul] at heq0
  exact (mul_eq_zero.mp heq0).resolve_left hR.ne'

/-- Regularized cross-term integration by parts on `S_R^d` for fixed `ε > 0`. -/
private lemma regularized_cross_eq {d : ℕ} {s R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {v : Amb d → Amb d} (hv : ContDiff ℝ 1 v)
    (hv_tan : ∀ y : S d, ⟪v (R • (y : Amb d)), (y : Amb d)⟫ = 0) (a : S d) :
    ∫ y : S d, -s * (‖R • (a : Amb d) - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
        ⟪v (R • (a : Amb d)) - v (R • (y : Amb d)), R • (a : Amb d) - R • (y : Amb d)⟫ ∂(sigma d) =
      -(sphereArea d)⁻¹ * ∫ y : S d,
        (‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2) *
          sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) := by
  let g : Amb d → ℝ := fun p => (‖p - R • (a : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2)
  have hg_cd : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun p : Amb d => ‖p - R • (a : Amb d)‖ ^ 2 + ε ^ 2) :=
      ((contDiff_id.sub contDiff_const).norm_sq ℝ).add contDiff_const
    exact h1.rpow_const_of_ne (fun p => (by positivity : 0 < ‖p - R • (a : Amb d)‖ ^ 2 + ε ^ 2).ne')
  have hg_fderiv : ∀ p ξ : Amb d, fderiv ℝ g p ξ =
      -s * (‖p - R • (a : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) * ⟪ξ, p - R • (a : Amb d)⟫ := by
    intro p ξ
    have hsub : HasFDerivAt (fun q : Amb d => q - R • (a : Amb d)) (ContinuousLinearMap.id ℝ (Amb d)) p :=
      (hasFDerivAt_id p).sub_const _
    have hnsq : HasFDerivAt (fun q : Amb d => ‖q - R • (a : Amb d)‖ ^ 2 + ε ^ 2)
        ((2 : ℝ) • (innerSL ℝ (p - R • (a : Amb d)))) p := by
      have h1 := (hsub.inner ℝ hsub).add_const (ε ^ 2)
      have heq : (fun q : Amb d => ‖q - R • (a : Amb d)‖ ^ 2 + ε ^ 2) =
          fun q => ⟪q - R • (a : Amb d), q - R • (a : Amb d)⟫ + ε ^ 2 :=
        funext fun q => by rw [real_inner_self_eq_norm_sq]
      rw [heq]
      refine h1.congr_fderiv ?_
      ext u; simp [innerSL_apply_apply, real_inner_comm (p - R • (a : Amb d)) u, inner_sub_left,
        real_inner_smul_left]; ring
    have hden : 0 < ‖p - R • (a : Amb d)‖ ^ 2 + ε ^ 2 := by positivity
    have hrp := hnsq.rpow_const (p := -s / 2) (Or.inl hden.ne')
    rw [hrp.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm ξ]
    ring
  -- Split ⟪v(Ra) - v(Ry), Ra - Ry⟫ = ⟪v(Ra), Ra - Ry⟫ + ⟪v(Ry), Ry - Ra⟫
  have hsplit : ∀ y : S d,
      -s * (‖R • (a : Amb d) - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
          ⟪v (R • (a : Amb d)) - v (R • (y : Amb d)), R • (a : Amb d) - R • (y : Amb d)⟫ =
        -s * (‖R • (a : Amb d) - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
            ⟪v (R • (a : Amb d)), R • (a : Amb d) - R • (y : Amb d)⟫ +
          ⟪sphereGrad R g (R • (y : Amb d)), v (R • (y : Amb d))⟫ := by
    intro y
    have htan : ⟪v (R • (y : Amb d)), R • (y : Amb d)⟫ = 0 := by
      rw [real_inner_smul_right, hv_tan y, mul_zero]
    rw [inner_sphereGrad_of_tangent g htan, hg_fderiv,
      norm_sub_rev (R • (y : Amb d)) (R • (a : Amb d)),
      inner_sub_left, show R • (y : Amb d) - R • (a : Amb d) = -(R • (a : Amb d) - R • (y : Amb d)) by abel,
      inner_neg_right]
    ring
  have hRy : Continuous fun y : S d => R • (y : Amb d) :=
    (continuous_const (y := R)).smul continuous_subtype_val
  have hcont1 : Continuous (fun y : S d =>
      -s * (‖R • (a : Amb d) - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
        ⟪v (R • (a : Amb d)), R • (a : Amb d) - R • (y : Amb d)⟫) := by
    have hrp : Continuous fun y : S d =>
        (‖R • (a : Amb d) - R • (y : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) :=
      ((((continuous_const (y := R • (a : Amb d))).sub hRy).norm.pow 2).add
        (continuous_const (y := ε ^ 2))).rpow_const fun _ => Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; positivity)
    exact ((continuous_const (y := -s)).mul hrp).mul
      ((continuous_const (y := v (R • (a : Amb d)))).inner
        ((continuous_const (y := R • (a : Amb d))).sub hRy))
  have hcont2 : Continuous (fun y : S d => ⟪sphereGrad R g (R • (y : Amb d)), v (R • (y : Amb d))⟫) := by
    have heq : (fun y : S d => ⟪sphereGrad R g (R • (y : Amb d)), v (R • (y : Amb d))⟫) =
        fun y : S d => -s * (‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
          ⟪v (R • (y : Amb d)), R • (y : Amb d) - R • (a : Amb d)⟫ := funext fun y => by
      have htan : ⟪v (R • (y : Amb d)), R • (y : Amb d)⟫ = 0 := by
        rw [real_inner_smul_right, hv_tan y, mul_zero]
      rw [inner_sphereGrad_of_tangent g htan, hg_fderiv]
    rw [heq]
    have hrp : Continuous fun y : S d =>
        (‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) :=
      (((hRy.sub (continuous_const (y := R • (a : Amb d)))).norm.pow 2).add
        (continuous_const (y := ε ^ 2))).rpow_const fun _ => Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; positivity)
    exact ((continuous_const (y := -s)).mul hrp).mul
      ((hv.continuous.comp hRy).inner (hRy.sub (continuous_const (y := R • (a : Amb d)))))
  simp_rw [hsplit]
  rw [integral_add
    (hcont1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    uniform_tangent_grad_zero hR hε a (hv_tan a), zero_add, integral_sigma]
  have hdiv_th := sphere_div_theorem hR hg_cd hv hv_tan
  have hcont3 : Continuous (fun y : S d => g (R • (y : Amb d)) * sphereDiv R v (R • (y : Amb d))) :=
    (hg_cd.continuous.comp ((continuous_const (y := R)).smul continuous_subtype_val)).mul
      (continuous_sphereDiv_on_sphere hv)
  have hcont2_s : Integrable (fun y : S d => ⟪sphereGrad R g (R • (y : Amb d)), v (R • (y : Amb d))⟫)
      (surfMeasure d) :=
    hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont3_s : Integrable (fun y : S d => g (R • (y : Amb d)) * sphereDiv R v (R • (y : Amb d)))
      (surfMeasure d) :=
    hcont3.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hcont2_s hcont3_s] at hdiv_th
  have hneg : ∫ y : S d, ⟪sphereGrad R g (R • (y : Amb d)), v (R • (y : Amb d))⟫ ∂(surfMeasure d) =
      -(∫ y : S d, g (R • (y : Amb d)) * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d)) := by
    linarith
  rw [hneg]; ring

/-- Regularized uniform-uniform double integral vanishes identically for every `ε > 0`. -/
private lemma regularized_double_zero {d : ℕ} {s R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {v : Amb d → Amb d} (hv : ContDiff ℝ 1 v)
    (hv_tan : ∀ y : S d, ⟪v (R • (y : Amb d)), (y : Amb d)⟫ = 0) :
    ∫ y₁ : S d, ∫ y₂ : S d,
      -s * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
        ⟪v (R • (y₁ : Amb d)) - v (R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫
      ∂(sigma d) ∂(sigma d) = 0 := by
  let f1 : S d → S d → ℝ := fun y₁ y₂ =>
    -s * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
      ⟪v (R • (y₁ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫
  let f2 : S d → S d → ℝ := fun y₁ y₂ => f1 y₂ y₁
  have hR1 : Continuous fun p : S d × S d => R • (p.1 : Amb d) :=
    (continuous_const (y := R)).smul (continuous_subtype_val.comp continuous_fst)
  have hR2 : Continuous fun p : S d × S d => R • (p.2 : Amb d) :=
    (continuous_const (y := R)).smul (continuous_subtype_val.comp continuous_snd)
  have hcont_prod : Continuous (fun p : S d × S d => f1 p.1 p.2) := by
    have hrp : Continuous fun p : S d × S d =>
        (‖R • (p.1 : Amb d) - R • (p.2 : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) :=
      (((hR1.sub hR2).norm.pow 2).add (continuous_const (y := ε ^ 2))).rpow_const
        fun _ => Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; positivity)
    exact ((continuous_const (y := -s)).mul hrp).mul
      ((hv.continuous.comp hR1).inner (hR1.sub hR2))
  have hint_f1 : Integrable (fun p : S d × S d => f1 p.1 p.2) ((sigma d).prod (sigma d)) :=
    hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_f2 : Integrable (fun p : S d × S d => f2 p.1 p.2) ((sigma d).prod (sigma d)) :=
    (hcont_prod.comp continuous_swap).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : ∀ y₁ y₂ : S d,
      -s * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
        ⟪v (R • (y₁ : Amb d)) - v (R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫ =
      f1 y₁ y₂ + f2 y₁ y₂ := fun y₁ y₂ => by
    dsimp only [f1, f2]
    rw [norm_sub_rev (R • (y₂ : Amb d)) (R • (y₁ : Amb d)), inner_sub_left,
      show R • (y₂ : Amb d) - R • (y₁ : Amb d) = -(R • (y₁ : Amb d) - R • (y₂ : Amb d)) by abel,
      inner_neg_right]
    ring
  simp_rw [hsplit]
  have hinner : ∀ y₁ : S d, ∫ y₂ : S d, (f1 y₁ y₂ + f2 y₁ y₂) ∂(sigma d) =
      (∫ y₂ : S d, f1 y₁ y₂ ∂(sigma d)) + ∫ y₂ : S d, f2 y₁ y₂ ∂(sigma d) := fun y₁ =>
    integral_add
      ((hcont_prod.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((hcont_prod.comp continuous_swap).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  simp_rw [hinner]
  have hzero1 : ∀ y₁ : S d, ∫ y₂ : S d, f1 y₁ y₂ ∂(sigma d) = 0 := fun y₁ =>
    uniform_tangent_grad_zero hR hε y₁ (hv_tan y₁)
  simp_rw [hzero1, zero_add]
  rw [integral_integral_swap hint_f2]
  simp_rw [show ∀ y₂ : S d, ∫ y₁ : S d, f2 y₁ y₂ ∂(sigma d) = 0 from fun y₂ => hzero1 y₂]
  simp

private lemma first_var_kernel_dom {d : ℕ} {s R Lv : ℝ} (hs0 : 0 < s) (hR : 0 < R) (hLv_pos : 0 < Lv)
    {v : Amb d → Amb d}
    (hv_lip : ∀ p q : S d, ‖v (R • (p : Amb d)) - v (R • (q : Amb d))‖ ≤
      Lv * ‖R • (p : Amb d) - R • (q : Amb d)‖)
    {ε : ℝ} (hε : 0 < ε) (p q : S d) (hpq : p ≠ q) :
    |-s * (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
      ⟪v (R • (p : Amb d)) - v (R • (q : Amb d)), R • (p : Amb d) - R • (q : Amb d)⟫| ≤
      s * Lv * R ^ (-s) * ‖(p : Amb d) - (q : Amb d)‖ ^ (-s) := by
  have hne : (p : Amb d) - (q : Amb d) ≠ 0 := sub_ne_zero.mpr (fun h => hpq (Subtype.ext h))
  have hdist_pos : 0 < ‖R • (p : Amb d) - R • (q : Amb d)‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_pos hR (norm_pos_iff.mpr hne)
  have hden_pos : 0 < ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2 := by positivity
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos hs0, abs_of_pos (Real.rpow_pos_of_pos hden_pos _)]
  have hinn : |⟪v (R • (p : Amb d)) - v (R • (q : Amb d)), R • (p : Amb d) - R • (q : Amb d)⟫| ≤
      Lv * ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 := by
    calc |⟪v (R • (p : Amb d)) - v (R • (q : Amb d)), R • (p : Amb d) - R • (q : Amb d)⟫|
        ≤ ‖v (R • (p : Amb d)) - v (R • (q : Amb d))‖ * ‖R • (p : Amb d) - R • (q : Amb d)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (Lv * ‖R • (p : Amb d) - R • (q : Amb d)‖) * ‖R • (p : Amb d) - R • (q : Amb d)‖ :=
          mul_le_mul_of_nonneg_right (hv_lip p q) (norm_nonneg _)
      _ = Lv * ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 := by ring
  have hsq_le : ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 ≤
      ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2 := by linarith [sq_nonneg ε]
  have hpow1 : (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
      (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2) =
      (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2) := by
    rw [← Real.rpow_add_one hden_pos.ne']; congr 1; ring
  have hpow2 : (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2) ≤
      ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ (-s) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (pow_pos hdist_pos 2) hsq_le (by linarith : -s / 2 ≤ 0)
    refine h1.trans_eq ?_
    rw [← Real.rpow_natCast ‖R • (p : Amb d) - R • (q : Amb d)‖ 2,
      ← Real.rpow_mul hdist_pos.le]
    congr 1; push_cast; ring
  have hscale_r : ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ (-s) =
      R ^ (-s) * ‖(p : Amb d) - (q : Amb d)‖ ^ (-s) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _)]
  calc s * (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
        |⟪v (R • (p : Amb d)) - v (R • (q : Amb d)), R • (p : Amb d) - R • (q : Amb d)⟫|
      ≤ s * (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
          (Lv * ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hinn (by positivity)
    _ ≤ s * (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
          (Lv * (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hLv_pos.le) (by positivity)
    _ = s * Lv * ((‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
          (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2)) := by ring
    _ = s * Lv * (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2) := by rw [hpow1]
    _ ≤ s * Lv * ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ (-s) :=
        mul_le_mul_of_nonneg_left hpow2 (by positivity)
    _ = s * Lv * R ^ (-s) * ‖(p : Amb d) - (q : Amb d)‖ ^ (-s) := by rw [hscale_r]; ring

private lemma first_var_kernel_pt {d : ℕ} {s R : ℝ} (hR : 0 < R) {v : Amb d → Amb d}
    (p q : S d) (hpq : p ≠ q) :
    Tendsto (fun n : ℕ => -s * (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2) ^ (-s / 2 - 1) *
        ⟪v (R • (p : Amb d)) - v (R • (q : Amb d)), R • (p : Amb d) - R • (q : Amb d)⟫)
      atTop
      (nhds (-s * ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ (-s - 2) *
        ⟪v (R • (p : Amb d)) - v (R • (q : Amb d)), R • (p : Amb d) - R • (q : Amb d)⟫)) := by
  have hε_lim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdist_pos : 0 < ‖R • (p : Amb d) - R • (q : Amb d)‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hpq (Subtype.ext h)))
  have hbase : Tendsto (fun n : ℕ => ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2)
      atTop (nhds (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add (hε_lim.pow 2)
  have hrp := hbase.rpow_const (p := -s / 2 - 1) (Or.inl (pow_pos hdist_pos 2).ne')
  have hpow : (‖R • (p : Amb d) - R • (q : Amb d)‖ ^ 2) ^ (-s / 2 - 1) =
      ‖R • (p : Amb d) - R • (q : Amb d)‖ ^ (-s - 2) := by
    rw [← Real.rpow_natCast ‖R • (p : Amb d) - R • (q : Amb d)‖ 2,
      ← Real.rpow_mul hdist_pos.le]
    congr 1; ring
  rw [hpow] at hrp
  exact (hrp.const_mul (-s)).mul_const _

private lemma first_var_kernel_cont {d : ℕ} {s R ε : ℝ} (hε : 0 < ε)
    {v : Amb d → Amb d} (hv : ContDiff ℝ 1 v) :
    Continuous (fun p : S d × S d =>
      -s * (‖R • (p.1 : Amb d) - R • (p.2 : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) *
        ⟪v (R • (p.1 : Amb d)) - v (R • (p.2 : Amb d)), R • (p.1 : Amb d) - R • (p.2 : Amb d)⟫) := by
  have hR1 : Continuous fun p : S d × S d => R • (p.1 : Amb d) :=
    (continuous_const (y := R)).smul (continuous_subtype_val.comp continuous_fst)
  have hR2 : Continuous fun p : S d × S d => R • (p.2 : Amb d) :=
    (continuous_const (y := R)).smul (continuous_subtype_val.comp continuous_snd)
  have hrp : Continuous fun p : S d × S d =>
      (‖R • (p.1 : Amb d) - R • (p.2 : Amb d)‖ ^ 2 + ε ^ 2) ^ (-s / 2 - 1) :=
    (((hR1.sub hR2).norm.pow 2).add (continuous_const (y := ε ^ 2))).rpow_const
      fun _ => Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; positivity)
  exact ((continuous_const (y := -s)).mul hrp).mul
    (((hv.continuous.comp hR1).sub (hv.continuous.comp hR2)).inner (hR1.sub hR2))

private lemma first_var_cross_limit {d : ℕ} (hd : 2 ≤ d) {s R Lv : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) (hR : 0 < R) (hLv_pos : 0 < Lv)
    {v : Amb d → Amb d} (hv : ContDiff ℝ 1 v)
    (hv_tan : ∀ y : S d, ⟪v (R • (y : Amb d)), (y : Amb d)⟫ = 0)
    (hv_lip : ∀ p q : S d, ‖v (R • (p : Amb d)) - v (R • (q : Amb d))‖ ≤
      Lv * ‖R • (p : Amb d) - R • (q : Amb d)‖) (a : S d) :
    ∫ y : S d, -s * ‖R • (a : Amb d) - R • (y : Amb d)‖ ^ (-s - 2) *
        ⟪v (R • (a : Amb d)) - v (R • (y : Amb d)), R • (a : Amb d) - R • (y : Amb d)⟫ ∂(sigma d) =
      -(sphereArea d)⁻¹ * ∫ y : S d,
        R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) *
          sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) := by
  let εseq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < εseq n := fun n => by dsimp [εseq]; positivity
  have hε_lim : Tendsto εseq atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hae_ne : ∀ᵐ y ∂(sigma d), y ≠ a := by
    rw [ae_iff, show {y : S d | ¬ y ≠ a} = {a} by ext y; simp]
    exact sigma_singleton_zero hd a
  have hae_ne_s : ∀ᵐ y ∂(surfMeasure d), y ≠ a := by
    rw [ae_iff, show {y : S d | ¬ y ≠ a} = {a} by ext y; simp]
    exact surfMeasure_singleton_zero hd a
  have hLHS_t : Tendsto (fun n => ∫ y : S d,
        -s * (‖R • (a : Amb d) - R • (y : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2 - 1) *
          ⟪v (R • (a : Amb d)) - v (R • (y : Amb d)), R • (a : Amb d) - R • (y : Amb d)⟫ ∂(sigma d))
      atTop (nhds (∫ y : S d, -s * ‖R • (a : Amb d) - R • (y : Amb d)‖ ^ (-s - 2) *
        ⟪v (R • (a : Amb d)) - v (R • (y : Amb d)), R • (a : Amb d) - R • (y : Amb d)⟫ ∂(sigma d))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y : S d => s * Lv * R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s))
      (fun n => ((first_var_kernel_cont (s := s) (R := R) (hε_pos n) hv).comp
        ((continuous_const (y := a)).prodMk continuous_id)).aestronglyMeasurable)
      ((integral_riesz_sigma hd hsd a).1.const_mul _)
      (fun n => hae_ne.mono fun y hy => by
        rw [Real.norm_eq_abs, norm_sub_rev (y : Amb d) (a : Amb d)]
        exact first_var_kernel_dom hs0 hR hLv_pos hv_lip (hε_pos n) a y hy.symm)
      (hae_ne.mono fun y hy => first_var_kernel_pt hR a y hy.symm)
  have hsd_cont : Continuous (fun y : S d => sphereDiv R v (R • (y : Amb d))) :=
    continuous_sphereDiv_on_sphere hv
  obtain ⟨y0, _, hy0_max⟩ := isCompact_univ.exists_isMaxOn ⟨a, Set.mem_univ a⟩ hsd_cont.abs.continuousOn
  let M_div : ℝ := max |sphereDiv R v (R • (y0 : Amb d))| 1
  have hMdiv_pos : 0 < M_div := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdiv_le : ∀ y : S d, |sphereDiv R v (R • (y : Amb d))| ≤ M_div := fun y =>
    (hy0_max (Set.mem_univ y)).trans (le_max_left _ _)
  have hRy : Continuous fun y : S d => R • (y : Amb d) :=
    (continuous_const (y := R)).smul continuous_subtype_val
  have hRHS_t : Tendsto (fun n => -(sphereArea d)⁻¹ * ∫ y : S d,
        (‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2) *
          sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d))
      atTop (nhds (-(sphereArea d)⁻¹ * ∫ y : S d,
        R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) *
          sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d))) := by
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence
      (fun y : S d => R ^ (-s) * M_div * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s))
      (fun n => ((((hRy.sub (continuous_const (y := R • (a : Amb d)))).norm.pow 2).add
        (continuous_const (y := (εseq n) ^ 2))).rpow_const
          (fun _ => Or.inl (by dsimp only [Pi.add_apply, Pi.pow_apply]; have := hε_pos n; positivity))
            |>.mul hsd_cont).aestronglyMeasurable)
      ((integrable_sigma_iff.mp (integral_riesz_sigma hd hsd a).1).const_mul _)
      (fun n => hae_ne_s.mono fun y hy => ?_)
      (hae_ne_s.mono fun y hy => ?_))
    · have hdist_pos : 0 < ‖R • (y : Amb d) - R • (a : Amb d)‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
        exact mul_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hy (Subtype.ext h)))
      have hden_ge : ‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2 ≤
          ‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2 + (εseq n) ^ 2 := by linarith [sq_nonneg (εseq n)]
      have hpow : (‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2) ≤
          R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (pow_pos hdist_pos 2) hden_ge (by linarith : -s / 2 ≤ 0)
        refine h1.trans_eq ?_
        rw [← Real.rpow_natCast ‖R • (y : Amb d) - R • (a : Amb d)‖ 2,
          ← Real.rpow_mul hdist_pos.le, show ((2 : ℕ) : ℝ) * (-s / 2) = -s by push_cast; ring,
          ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      calc (‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2) *
            |sphereDiv R v (R • (y : Amb d))|
          ≤ (R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s)) * M_div :=
            mul_le_mul hpow (hdiv_le y) (abs_nonneg _) (by positivity)
        _ = R ^ (-s) * M_div * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) := by ring
    · have hdist_pos : 0 < ‖R • (y : Amb d) - R • (a : Amb d)‖ := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hR.le]
        exact mul_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hy (Subtype.ext h)))
      have hbase : Tendsto (fun n => ‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2 + (εseq n) ^ 2)
          atTop (nhds (‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have hrp := hbase.rpow_const (p := -s / 2) (Or.inl (pow_pos hdist_pos 2).ne')
      have hlim : (‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2) ^ (-s / 2) =
          R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) := by
        rw [← Real.rpow_natCast ‖R • (y : Amb d) - R • (a : Amb d)‖ 2,
          ← Real.rpow_mul hdist_pos.le, show ((2 : ℕ) : ℝ) * (-s / 2) = -s by push_cast; ring,
          ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg _)]
      rw [hlim] at hrp
      exact hrp.mul_const _
  have hEq_n : ∀ n : ℕ,
      (∫ y : S d, -s * (‖R • (a : Amb d) - R • (y : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2 - 1) *
        ⟪v (R • (a : Amb d)) - v (R • (y : Amb d)), R • (a : Amb d) - R • (y : Amb d)⟫ ∂(sigma d)) =
      -(sphereArea d)⁻¹ * ∫ y : S d,
        (‖R • (y : Amb d) - R • (a : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2) *
          sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) := fun n =>
    regularized_cross_eq hR (hε_pos n) hv hv_tan a
  simp_rw [hEq_n] at hLHS_t
  exact tendsto_nhds_unique hLHS_t hRHS_t

private lemma first_var_double_limit {d : ℕ} (hd : 2 ≤ d) {s R Lv : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ)) (hR : 0 < R) (hLv_pos : 0 < Lv)
    {v : Amb d → Amb d} (hv : ContDiff ℝ 1 v)
    (hv_tan : ∀ y : S d, ⟪v (R • (y : Amb d)), (y : Amb d)⟫ = 0)
    (hv_lip : ∀ p q : S d, ‖v (R • (p : Amb d)) - v (R • (q : Amb d))‖ ≤
      Lv * ‖R • (p : Amb d) - R • (q : Amb d)‖) :
    ∫ y₁ : S d, ∫ y₂ : S d, -s * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) *
        ⟪v (R • (y₁ : Amb d)) - v (R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫
      ∂(sigma d) ∂(sigma d) = 0 := by
  let εseq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < εseq n := fun n => by dsimp [εseq]; positivity
  have hinner_lim : ∀ y₁ : S d,
      Tendsto (fun n => ∫ y₂ : S d,
          -s * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2 - 1) *
            ⟪v (R • (y₁ : Amb d)) - v (R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫ ∂(sigma d))
        atTop (nhds (∫ y₂ : S d, -s * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) *
          ⟪v (R • (y₁ : Amb d)) - v (R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫ ∂(sigma d))) := fun y₁ => by
    have hae_ne : ∀ᵐ y₂ ∂(sigma d), y₂ ≠ y₁ := by
      rw [ae_iff, show {y₂ : S d | ¬ y₂ ≠ y₁} = {y₁} by ext y₂; simp]
      exact sigma_singleton_zero hd y₁
    refine tendsto_integral_of_dominated_convergence
      (fun y₂ : S d => s * Lv * R ^ (-s) * ‖(y₂ : Amb d) - (y₁ : Amb d)‖ ^ (-s))
      (fun n => ((first_var_kernel_cont (s := s) (R := R) (hε_pos n) hv).comp
        ((continuous_const (y := y₁)).prodMk continuous_id)).aestronglyMeasurable)
      ((integral_riesz_sigma hd hsd y₁).1.const_mul _)
      (fun n => hae_ne.mono fun y₂ hy₂ => by
        rw [Real.norm_eq_abs, norm_sub_rev (y₂ : Amb d) (y₁ : Amb d)]
        exact first_var_kernel_dom hs0 hR hLv_pos hv_lip (hε_pos n) y₁ y₂ hy₂.symm)
      (hae_ne.mono fun y₂ hy₂ => first_var_kernel_pt hR y₁ y₂ hy₂.symm)
  have houter_lim : Tendsto (fun n => ∫ y₁ : S d, ∫ y₂ : S d,
        -s * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2 - 1) *
          ⟪v (R • (y₁ : Amb d)) - v (R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫
        ∂(sigma d) ∂(sigma d))
      atTop (nhds (∫ y₁ : S d, ∫ y₂ : S d,
        -s * ‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ (-s - 2) *
          ⟪v (R • (y₁ : Amb d)) - v (R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫
        ∂(sigma d) ∂(sigma d))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => s * Lv * R ^ (-s) * uniformPotential d s)
      (fun n => (first_var_kernel_cont (s := s) (R := R) (hε_pos n) hv).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
      (integrable_const _)
      (fun n => ae_of_all _ fun y₁ => by
        have hae_ne : ∀ᵐ y₂ ∂(sigma d), y₂ ≠ y₁ := by
          rw [ae_iff, show {y₂ : S d | ¬ y₂ ≠ y₁} = {y₁} by ext y₂; simp]
          exact sigma_singleton_zero hd y₁
        have hcont_y₂ := (first_var_kernel_cont (s := s) (R := R) (hε_pos n) hv).comp
          ((continuous_const (y := y₁)).prodMk continuous_id)
        rw [Real.norm_eq_abs]
        calc |∫ y₂ : S d, -s * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2 - 1) *
                ⟪v (R • (y₁ : Amb d)) - v (R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫ ∂(sigma d)|
            ≤ ∫ y₂ : S d, |-s * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2 - 1) *
                ⟪v (R • (y₁ : Amb d)) - v (R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫| ∂(sigma d) :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y₂ : S d, s * Lv * R ^ (-s) * ‖(y₂ : Amb d) - (y₁ : Amb d)‖ ^ (-s) ∂(sigma d) :=
              integral_mono_ae (hcont_y₂.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
                ((integral_riesz_sigma hd hsd y₁).1.const_mul _)
                (hae_ne.mono fun y₂ hy₂ => by
                  dsimp only
                  rw [norm_sub_rev (y₂ : Amb d) (y₁ : Amb d)]
                  exact first_var_kernel_dom hs0 hR hLv_pos hv_lip (hε_pos n) y₁ y₂ hy₂.symm)
          _ = s * Lv * R ^ (-s) * uniformPotential d s := by
              rw [integral_const_mul, (integral_riesz_sigma hd hsd y₁).2])
      (ae_of_all _ hinner_lim)
  have hzero_n : ∀ n : ℕ, ∫ y₁ : S d, ∫ y₂ : S d,
      -s * (‖R • (y₁ : Amb d) - R • (y₂ : Amb d)‖ ^ 2 + (εseq n) ^ 2) ^ (-s / 2 - 1) *
        ⟪v (R • (y₁ : Amb d)) - v (R • (y₂ : Amb d)), R • (y₁ : Amb d) - R • (y₂ : Amb d)⟫
      ∂(sigma d) ∂(sigma d) = 0 := fun n =>
    regularized_double_zero hR (hε_pos n) hv hv_tan
  simp_rw [hzero_n] at houter_lim
  exact tendsto_nhds_unique houter_lim tendsto_const_nhds

/-- Exact first variation identity §15 (19):
`B_v(k) = 2 * (sphereArea d)⁻¹ * R^d * ∫ F0 * sphereDiv R v ∂(surfMeasure d)`. -/
theorem first_var_identity {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {s : ℝ}
    (hs0 : 0 < s) (hsd : s < (d : ℝ))
    {x : Fin N → S d} (hmin : IsMinimizer d s N x)
    {v : Amb d → Amb d} (hv : ContDiff ℝ 1 v)
    (hv_tan : ∀ y : S d, ⟪v ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (y : Amb d)), (y : Amb d)⟫ = 0) :
    let R : ℝ := (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
    Part4bClippedEnergy.nuDouble d N x
      (fun a b => -s * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫) =
    2 * (sphereArea d)⁻¹ * R ^ d *
      ∫ y : S d, F0 s x y * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) := by
  intro R
  have hR : 0 < R := Part4bClippedEnergy.scaleR_pos hN
  have hRd : R ^ d = (N : ℝ) := Part4bClippedEnergy.scaleR_pow_d (by omega) hN
  obtain ⟨p0, _, hp0_max⟩ := (isCompact_closedBall (0 : Amb d) R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩ (hv.continuous_fderiv (by simp)).norm.continuousOn
  let Lv : ℝ := max ‖fderiv ℝ v p0‖ 1
  have hLv_pos : 0 < Lv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hv_lip : ∀ p q : S d, ‖v (R • (p : Amb d)) - v (R • (q : Amb d))‖ ≤
      Lv * ‖R • (p : Amb d) - R • (q : Amb d)‖ := fun p q => by
    have hmem : ∀ u : S d, R • (u : Amb d) ∈ Metric.closedBall (0 : Amb d) R := fun u => by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le]
      simp
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hv.differentiable (by simp) y))
      (fun y hy => (hp0_max hy).trans (le_max_left _ _))
      (convex_closedBall (0 : Amb d) R) (hmem q) (hmem p)
  let K : Amb d → Amb d → ℝ := fun a b => -s * ‖a - b‖ ^ (-s - 2) * ⟪v a - v b, a - b⟫
  have hcross_eq : ∀ a : S d,
      ∫ y : S d, K (R • (a : Amb d)) (R • (y : Amb d)) ∂(sigma d) =
        -(sphereArea d)⁻¹ * ∫ y : S d,
          R ^ (-s) * ‖(y : Amb d) - (a : Amb d)‖ ^ (-s) *
            sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) := fun a =>
    first_var_cross_limit hd hs0 hsd hR hLv_pos hv hv_tan hv_lip a
  have hdouble_zero : ∫ y₁ : S d, ∫ y₂ : S d, K (R • (y₁ : Amb d)) (R • (y₂ : Amb d))
      ∂(sigma d) ∂(sigma d) = 0 :=
    first_var_double_limit hd hs0 hsd hR hLv_pos hv hv_tan hv_lip
  -- Step C: Assemble all 4 terms of nuDouble and rewrite totalPot → F0 via sphere_div_integral_zero
  have hK_symm : ∀ a b : Amb d, K a b = K b a := fun a b => by
    dsimp only [K]
    rw [norm_sub_rev a b, show b - a = -(a - b) by abel, show v b - v a = -(v a - v b) by abel,
      inner_neg_left, inner_neg_right, neg_neg]
  unfold Part4bClippedEnergy.nuDouble
  change (∑ i : Fin N, ∑ j : Fin N, if i = j then (0 : ℝ) else K (R • (x i : Amb d)) (R • (x j : Amb d)))
    - (N : ℝ) * ∑ i : Fin N, ∫ y : S d, K (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d)
    - (N : ℝ) * ∑ j : Fin N, ∫ y : S d, K (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)
    + (N : ℝ) ^ 2 * ∫ y₁ : S d, ∫ y₂ : S d, K (R • (y₁ : Amb d)) (R • (y₂ : Amb d)) ∂(sigma d) ∂(sigma d) = _
  rw [particle_term_zero hN hmin hv_tan, hdouble_zero, mul_zero, add_zero, zero_sub]
  have hsymm_sum : (∑ j : Fin N, ∫ y : S d, K (R • (y : Amb d)) (R • (x j : Amb d)) ∂(sigma d)) =
      ∑ i : Fin N, ∫ y : S d, K (R • (x i : Amb d)) (R • (y : Amb d)) ∂(sigma d) :=
    Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun y => hK_symm _ _)
  rw [hsymm_sum]
  simp_rw [hcross_eq]
  have hsd_cont : Continuous (fun y : S d => sphereDiv R v (R • (y : Amb d))) :=
    continuous_sphereDiv_on_sphere hv
  obtain ⟨y0, _, hy0_max⟩ := isCompact_univ.exists_isMaxOn ⟨x ⟨0, by omega⟩, Set.mem_univ _⟩
    hsd_cont.abs.continuousOn
  have hint_i : ∀ i : Fin N, Integrable (fun y : S d =>
      R ^ (-s) * ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s) * sphereDiv R v (R • (y : Amb d))) (surfMeasure d) := by
    intro i
    refine ((integrable_sigma_iff.mp (integral_riesz_sigma hd hsd (x i)).1).const_mul
      (R ^ (-s) * |sphereDiv R v (R • (y0 : Amb d))|)).mono'
      (((measurable_const.mul
        ((continuous_subtype_val.sub (continuous_const (y := (x i : Amb d)))).norm.measurable.pow_const (-s))).mul
        hsd_cont.measurable).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR _),
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc R ^ (-s) * ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s) * |sphereDiv R v (R • (y : Amb d))|
        ≤ R ^ (-s) * ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s) * |sphereDiv R v (R • (y0 : Amb d))| :=
          mul_le_mul_of_nonneg_left (hy0_max (Set.mem_univ y)) (by positivity)
      _ = R ^ (-s) * |sphereDiv R v (R • (y0 : Amb d))| * ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s) := by ring
  have hsum_int : ∑ i : Fin N, ∫ y : S d,
        R ^ (-s) * ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s) * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) =
      ∫ y : S d, F0 s x y * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) := by
    rw [← integral_finsetSum Finset.univ fun i _ => hint_i i]
    have hRs_eq : R ^ (-s) = (h0 d N) ^ s := by
      unfold h0
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      dsimp only [R]
      rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le]
      congr 1; ring
    have hbg_zero : ∫ y : S d,
        ((h0 d N) ^ s * ((N : ℝ) * uniformPotential d s)) * sphereDiv R v (R • (y : Amb d)) ∂(surfMeasure d) = 0 := by
      rw [integral_const_mul, sphere_div_integral_zero hR hv hv_tan, mul_zero]
    have hint_tot : Integrable (fun y : S d =>
        (h0 d N) ^ s * totalPot s x y * sphereDiv R v (R • (y : Amb d))) (surfMeasure d) := by
      have heq : (fun y : S d => (h0 d N) ^ s * totalPot s x y * sphereDiv R v (R • (y : Amb d))) =
          fun y : S d => ∑ i : Fin N, R ^ (-s) * ‖(y : Amb d) - (x i : Amb d)‖ ^ (-s) *
            sphereDiv R v (R • (y : Amb d)) := funext fun y => by
        unfold totalPot; rw [hRs_eq, Finset.mul_sum, Finset.sum_mul]
      rw [heq]; exact integrable_finsetSum Finset.univ fun i _ => hint_i i
    have hint_bg : Integrable (fun y : S d =>
        ((h0 d N) ^ s * ((N : ℝ) * uniformPotential d s)) * sphereDiv R v (R • (y : Amb d))) (surfMeasure d) :=
      (hsd_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
    have hF0_rew : ∀ y : S d, F0 s x y * sphereDiv R v (R • (y : Amb d)) =
        (h0 d N) ^ s * totalPot s x y * sphereDiv R v (R • (y : Amb d)) -
        ((h0 d N) ^ s * ((N : ℝ) * uniformPotential d s)) * sphereDiv R v (R • (y : Amb d)) := fun y => by
      unfold F0; ring
    simp_rw [hF0_rew]
    rw [integral_sub hint_tot hint_bg, hbg_zero, sub_zero]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only; unfold totalPot; rw [hRs_eq, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.mul_sum, hsum_int, hRd]
  ring

end Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part6aFirstVar
