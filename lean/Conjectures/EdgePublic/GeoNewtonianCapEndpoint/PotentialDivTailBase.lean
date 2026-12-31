import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv (exists_smooth_step)
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereCountGauss

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase

/-! ### Section 1: Smooth First-Variation Form `B_sph_smooth` and Tail-Short Split -/

/-- Centered sphere first-variation form for a smooth covector kernel `G : E d → E d →L[ℝ] ℝ`. -/
def B_sph_smooth (d N : ℕ) (x : Fin N → Sphere d) (v : Sphere d → E d)
    (G : E d → E d →L[ℝ] ℝ) : ℝ :=
  let R : ℝ := R_scale d N
  let K : Sphere d → Sphere d → ℝ := fun ζ η => G (R • (ζ.1 - η.1)) (v ζ - v η)
  (∑ i : Fin N, ∑ j : Fin N, K (x i) (x j)) -
    (N : ℝ) * (∑ i : Fin N, ∫ η : Sphere d, K (x i) η ∂(σ d)) -
    (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K ζ (x j) ∂(σ d)) +
    (N : ℝ) ^ 2 * ∫ ζ : Sphere d, ∫ η : Sphere d, K ζ η ∂(σ d) ∂(σ d)

/-- Localized centered sphere bilinear form with scalar kernel `g : E d → E d → ℝ`,
vector component `f : E d → ℝ`, and localization weight `χ : E d → ℝ`. -/
def B_loc (d N : ℕ) (x : Fin N → Sphere d) (χ f : E d → ℝ) (g : E d → E d → ℝ) : ℝ :=
  let K : Sphere d → Sphere d → ℝ := fun ζ η => χ ζ.1 * g ζ.1 η.1 * (f ζ.1 - f η.1)
  (∑ i : Fin N, ∑ j : Fin N, K (x i) (x j)) -
    (N : ℝ) * (∑ i : Fin N, ∫ η : Sphere d, K (x i) η ∂(σ d)) -
    (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K ζ (x j) ∂(σ d)) +
    (N : ℝ) ^ 2 * ∫ ζ : Sphere d, ∫ η : Sphere d, K ζ η ∂(σ d) ∂(σ d)

/-- Scalar sphere centered discrepancy functional `ν(F) = ∑ F(x_j) - N ∫ F dσ`. -/
def sphDisc (d N : ℕ) (x : Fin N → Sphere d) (F : E d → ℝ) : ℝ :=
  (∑ j : Fin N, F (x j).1) - (N : ℝ) * ∫ η : Sphere d, F η.1 ∂(σ d)

lemma continuous_integrable_sphere {d : ℕ} {f : Sphere d → ℝ} (hf : Continuous f) :
    Integrable f (σ d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma fderiv_radial_eq {m : ℕ} {φ : ℝ → ℝ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf_eq : ∀ z, f z = φ ‖z‖) {z : EuclideanSpace ℝ (Fin m)} (hz : z ≠ 0)
    {φ' : ℝ} (hφ : HasDerivAt φ φ' ‖z‖) (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ f z v = (φ' / ‖z‖) * inner ℝ z v := by
  have hnorm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) => ‖w‖)
      ((‖z‖⁻¹ : ℝ) • innerSL ℝ z) z := by
    have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) => inner ℝ w w) ((2 : ℝ) • innerSL ℝ z) z := by
      refine ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_fderiv ?_
      ext w
      have hcomm : inner ℝ w z = inner ℝ z w := real_inner_comm z w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        fderivInnerCLM_apply, smul_apply, smul_eq_mul]
      change inner ℝ z w + inner ℝ w z = 2 * inner ℝ z w
      linarith
    have hnz : 0 < inner ℝ z z := real_inner_self_pos.mpr hz
    have hrt := (Real.hasDerivAt_sqrt hnz.ne').comp_hasFDerivAt z
      (f := fun w : EuclideanSpace ℝ (Fin m) => inner ℝ w w) hsq
    have hfun : (Real.sqrt ∘ fun w : EuclideanSpace ℝ (Fin m) => inner ℝ w w) = fun w => ‖w‖ := by
      funext w; change Real.sqrt (inner ℝ w w) = ‖w‖
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
    rw [hfun, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)] at hrt
    have hlin : (1 / (2 * ‖z‖)) • ((2 : ℝ) • innerSL ℝ z) = (‖z‖⁻¹ : ℝ) • innerSL ℝ z := by
      ext w; simp only [smul_apply, smul_eq_mul]; field_simp [(norm_pos_iff.mpr hz).ne']
    rwa [hlin] at hrt
  have hcomp := hφ.comp_hasFDerivAt z hnorm
  have hf' : (φ ∘ Norm.norm) = f := funext fun w => (hf_eq w).symm
  rw [hf'] at hcomp
  rw [hcomp.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private lemma hasDerivAt_tailK {s L r : ℝ} (hs : 0 < s) (hL : 0 < L) (hr : 0 < r) :
    HasDerivAt (tailK s L) (-s * r ^ (-s - 1) - shortKDeriv s L r) r := by
  have hrp : HasDerivAt (fun t : ℝ => t ^ (-s)) (-s * r ^ (-s - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hsh := hasDerivAt_shortK hs hL hr
  have hsub := hrp.sub hsh
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with t ht
  have ht' : 0 < t := ht
  change tailK s L t = t ^ (-s) - shortK s L t
  linarith [shortK_add_tailK hs hL ht']

private lemma tailK_step_add_shellK {s L r : ℝ} (hs : 0 < s) (hL : 0 < L) :
    tailK s L r = ShortKernel.shellK s ((2 * L) ^ (-2 : ℝ)) (L ^ (-2 : ℝ)) r + tailK s (2 * L) r := by
  have ha_pos : 0 < (2 * L) ^ (-2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hb_pos : 0 < L ^ (-2 : ℝ) := Real.rpow_pos_of_pos hL _
  have hab : (2 * L) ^ (-2 : ℝ) < L ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_neg hL.le,
      Real.rpow_natCast, Real.rpow_natCast]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)
  have hset : Ioo (0 : ℝ) (L ^ (-2 : ℝ)) =
      Ioo (0 : ℝ) ((2 * L) ^ (-2 : ℝ)) ∪ Ico ((2 * L) ^ (-2 : ℝ)) (L ^ (-2 : ℝ)) :=
    (Ioo_union_Ico_eq_Ioo ha_pos hab.le).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) ((2 * L) ^ (-2 : ℝ))) (Ico ((2 * L) ^ (-2 : ℝ)) (L ^ (-2 : ℝ))) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht2.1 ht1.2
  have hint_full : IntegrableOn (fun a : ℝ => Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1))
      (Ioo 0 (L ^ (-2 : ℝ))) volume := by
    have h1 : IntegrableOn (fun a : ℝ => a ^ (s / 2 - 1)) (Ioo 0 (L ^ (-2 : ℝ))) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hb_pos.le]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hmeas : Measurable (fun a : ℝ => Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1)) :=
      (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).measurable.mul
        (measurable_id.pow_const _)
    refine h1.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ha.1.le _))]
    have hexp : Real.exp (-a * r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ha.1, sq_nonneg r])
    nlinarith [Real.rpow_nonneg ha.1.le (s / 2 - 1)]
  have hint1 : IntegrableOn (fun a : ℝ => Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1))
      (Ioo 0 ((2 * L) ^ (-2 : ℝ))) volume :=
    hint_full.mono_set (Ioo_subset_Ioo_right hab.le)
  have hint2 : IntegrableOn (fun a : ℝ => Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1))
      (Ico ((2 * L) ^ (-2 : ℝ)) (L ^ (-2 : ℝ))) volume :=
    hint_full.mono_set (fun t ht => ⟨lt_of_lt_of_le ha_pos ht.1, ht.2⟩)
  have hIco_eq : ∫ a in Ico ((2 * L) ^ (-2 : ℝ)) (L ^ (-2 : ℝ)), Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1) =
      ∫ a in Ioo ((2 * L) ^ (-2 : ℝ)) (L ^ (-2 : ℝ)), Real.exp (-a * r ^ 2) * a ^ (s / 2 - 1) :=
    MeasureTheory.integral_Ico_eq_integral_Ioo
  unfold tailK ShortKernel.shellK
  rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Ico hint1 hint2, hIco_eq]
  ring

lemma tailKVec_dyadic_split {m : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (J : ℕ) :
    tailKVec m s L =
      (fun z => (∑ j ∈ Finset.range J,
          shellKVec m s ((2 ^ (j + 1) * L) ^ (-2 : ℝ)) ((2 ^ j * L) ^ (-2 : ℝ)) z) +
        tailKVec m s ((2 : ℝ) ^ J * L) z) := by
  funext z
  induction J with
  | zero => simp [tailKVec]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, add_assoc]
    congr 1
    dsimp [tailKVec, shellKVec]
    have hstep := tailK_step_add_shellK hs (show 0 < (2 : ℝ) ^ k * L by positivity) (r := ‖z‖)
    have hmul : 2 * ((2 : ℝ) ^ k * L) = (2 : ℝ) ^ (k + 1) * L := by rw [pow_succ]; ring
    rwa [hmul] at hstep

private lemma K_sh_measurable {d : ℕ} (hd : 2 ≤ d) {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {v : Sphere d → E d} (hv_cont : Continuous v) :
    Measurable (fun p : Sphere d × Sphere d =>
      if p.1 = p.2 then 0 else
        (shortKDeriv ((d : ℝ) - 1) L (R * ‖p.1.1 - p.2.1‖) / (R * ‖p.1.1 - p.2.1‖)) *
          inner ℝ (R • (p.1.1 - p.2.1)) (v p.1 - v p.2)) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcont : ContinuousOn (shortKDeriv ((d : ℝ) - 1) L) (Ioi 0) :=
    fun r hr => (hasDerivAt_shortKDeriv hs_pos hL hr).continuousAt.continuousWithinAt
  have hind : Measurable (Set.indicator (Ioi 0) (shortKDeriv ((d : ℝ) - 1) L)) := by
    have hp := ContinuousOn.measurable_piecewise (s := Ioi (0 : ℝ)) hcont (continuousOn_const (c := (0 : ℝ))) measurableSet_Ioi
    have heq : Set.indicator (Ioi 0) (shortKDeriv ((d : ℝ) - 1) L) =
        (Ioi 0).piecewise (shortKDeriv ((d : ℝ) - 1) L) (fun _ => (0 : ℝ)) := by
      funext r; by_cases hr : r ∈ Ioi (0 : ℝ) <;> simp [Set.indicator, Set.piecewise, hr]
    rwa [heq]
  have heq : (fun p : Sphere d × Sphere d =>
      if p.1 = p.2 then 0 else
        (shortKDeriv ((d : ℝ) - 1) L (R * ‖p.1.1 - p.2.1‖) / (R * ‖p.1.1 - p.2.1‖)) *
          inner ℝ (R • (p.1.1 - p.2.1)) (v p.1 - v p.2)) = fun p : Sphere d × Sphere d =>
      if p.1 = p.2 then 0 else
        (Set.indicator (Ioi 0) (shortKDeriv ((d : ℝ) - 1) L) (R * ‖p.1.1 - p.2.1‖) /
          (R * ‖p.1.1 - p.2.1‖)) * inner ℝ (R • (p.1.1 - p.2.1)) (v p.1 - v p.2) := by
    funext ⟨ζ, η⟩; by_cases hζη : ζ = η
    · simp only [hζη, ↓reduceIte]
    · have hr : 0 < R * ‖ζ.1 - η.1‖ := mul_pos hR (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hζη (Subtype.ext h))))
      simp only [hζη, ↓reduceIte, Set.indicator_of_mem (show R * ‖ζ.1 - η.1‖ ∈ Ioi (0 : ℝ) from hr)]
  rw [heq]
  have hdiff : Continuous (fun p : Sphere d × Sphere d => p.1.1 - p.2.1) :=
    (continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)
  have hr_m : Measurable (fun p : Sphere d × Sphere d => R * ‖p.1.1 - p.2.1‖) :=
    ((continuous_const (y := R)).mul hdiff.norm).measurable
  have hinner_m : Measurable (fun p : Sphere d × Sphere d =>
      inner ℝ (R • (p.1.1 - p.2.1)) (v p.1 - v p.2)) :=
    (((continuous_const (y := R)).smul hdiff).inner
      ((hv_cont.comp continuous_fst).sub (hv_cont.comp continuous_snd))).measurable
  have hdiag : MeasurableSet {p : Sphere d × Sphere d | p.1 = p.2} :=
    (isClosed_diagonal (X := Sphere d)).measurableSet
  exact Measurable.ite hdiag measurable_const (((hind.comp hr_m).div hr_m).mul hinner_m)

private lemma K_sh_integrable_of_lipschitz {d : ℕ} (hd : 2 ≤ d)
    {R L L_v : ℝ} (hR1 : 1 ≤ R) (hL : 0 < L) (hLv_nn : 0 ≤ L_v)
    {v : Sphere d → E d} (hv_lip : ∀ ζ η : Sphere d, ‖v ζ - v η‖ ≤ L_v * ‖ζ.1 - η.1‖) :
    let K_sh : Sphere d → Sphere d → ℝ := fun ζ η =>
      if ζ = η then 0 else
        (shortKDeriv ((d : ℝ) - 1) L (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
          inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
    (∀ ζ : Sphere d, Integrable (fun η => K_sh ζ η) (σ d)) ∧
    (∀ η : Sphere d, Integrable (fun ζ => K_sh ζ η) (σ d)) ∧
    Integrable (fun ζ => ∫ η, K_sh ζ η ∂(σ d)) (σ d) := by
  intro K_sh
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hR : 0 < R := by linarith
  have hv_cont : Continuous v := by
    rw [Metric.continuous_iff]; intro ζ ε hε
    refine ⟨ε / (L_v + 1), by positivity, fun η hη => ?_⟩
    rw [dist_eq_norm]
    have hd_eq : dist η ζ = ‖η.1 - ζ.1‖ := rfl
    calc ‖v η - v ζ‖ ≤ L_v * ‖η.1 - ζ.1‖ := hv_lip η ζ
      _ ≤ (L_v + 1) * ‖η.1 - ζ.1‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_v + 1) * (ε / (L_v + 1)) := by
          rw [← hd_eq]; exact mul_lt_mul_of_pos_left hη (by linarith)
      _ = ε := by field_simp [(by linarith : 0 < L_v + 1).ne']
  obtain ⟨C_sdg, hCsdg_pos, hCsdg⟩ := shortK_deriv_gauss_bound ((d : ℝ) - 1) hs_pos
  have hKsh_dom : ∀ ζ η : Sphere d, |K_sh ζ η| ≤
      (C_sdg * L_v * R ^ (-((d : ℝ) - 1))) * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1)) := fun ζ η => by
    by_cases hζη : ζ = η
    · subst hζη; simp [K_sh]; positivity
    · have hd_pos : 0 < ‖ζ.1 - η.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hζη (Subtype.ext h)))
      have hr_pos : 0 < R * ‖ζ.1 - η.1‖ := mul_pos hR hd_pos
      have hsd : |R * ‖ζ.1 - η.1‖ * shortKDeriv ((d : ℝ) - 1) L (R * ‖ζ.1 - η.1‖)| ≤
          C_sdg * (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1)) := by
        rw [← (hasDerivAt_shortK hs_pos hL hr_pos).deriv]
        refine (hCsdg L hL (R * ‖ζ.1 - η.1‖) hr_pos).trans ?_
        have hexp : Real.exp (-((R * ‖ζ.1 - η.1‖) ^ 2) / (2 * L ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        exact mul_le_of_le_one_right (by positivity) hexp
      have hin : |inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)| ≤ (R * ‖ζ.1 - η.1‖) * (L_v * ‖ζ.1 - η.1‖) := by
        calc |inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)|
            ≤ ‖R • (ζ.1 - η.1)‖ * ‖v ζ - v η‖ := abs_real_inner_le_norm _ _
          _ = (R * ‖ζ.1 - η.1‖) * ‖v ζ - v η‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
          _ ≤ (R * ‖ζ.1 - η.1‖) * (L_v * ‖ζ.1 - η.1‖) :=
              mul_le_mul_of_nonneg_left (hv_lip ζ η) hr_pos.le
      dsimp [K_sh]; simp only [hζη, ↓reduceIte]
      calc |(shortKDeriv ((d : ℝ) - 1) L (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
              inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)|
          = (|R * ‖ζ.1 - η.1‖ * shortKDeriv ((d : ℝ) - 1) L (R * ‖ζ.1 - η.1‖)| / (R * ‖ζ.1 - η.1‖) ^ 2) *
              |inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)| := by
            rw [abs_mul, abs_div, abs_of_pos hr_pos, abs_mul, abs_of_pos hr_pos]; field_simp [hr_pos.ne']
        _ ≤ (C_sdg * (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1)) / (R * ‖ζ.1 - η.1‖) ^ 2) *
              ((R * ‖ζ.1 - η.1‖) * (L_v * ‖ζ.1 - η.1‖)) :=
            mul_le_mul (div_le_div_of_nonneg_right hsd (sq_nonneg _)) hin (abs_nonneg _) (by positivity)
        _ = C_sdg * L_v * (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1)) / R := by
            field_simp [hr_pos.ne', hR.ne']
        _ ≤ C_sdg * L_v * (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1)) := div_le_self (by positivity) hR1
        _ = (C_sdg * L_v * R ^ (-((d : ℝ) - 1))) * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1)) := by
            rw [Real.mul_rpow hR.le hd_pos.le]; ring
  have hKsh_meas : Measurable (Function.uncurry K_sh) := K_sh_measurable hd hR hL hv_cont
  have hKsh_int1 : ∀ ζ : Sphere d, Integrable (fun η => K_sh ζ η) (σ d) := fun ζ => by
    have hdom := (newton_shell_inner hd (x := ζ.1) (norm_sphere_val ζ).le).1.const_mul
      (C_sdg * L_v * R ^ (-((d : ℝ) - 1)))
    refine hdom.mono' (hKsh_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    rw [Real.norm_eq_abs]; exact hKsh_dom ζ η
  have hKsh_int2 : ∀ η : Sphere d, Integrable (fun ζ => K_sh ζ η) (σ d) := fun η => by
    have hdom := (newton_shell_inner hd (x := η.1) (norm_sphere_val η).le).1.const_mul
      (C_sdg * L_v * R ^ (-((d : ℝ) - 1)))
    refine hdom.mono' (hKsh_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_eq_abs, norm_sub_rev]; exact hKsh_dom ζ η
  have hKsh_int_out : Integrable (fun ζ => ∫ η, K_sh ζ η ∂(σ d)) (σ d) := by
    have hbound : ∀ ζ : Sphere d, ‖∫ η, K_sh ζ η ∂(σ d)‖ ≤ C_sdg * L_v * R ^ (-((d : ℝ) - 1)) := fun ζ => by
      calc ‖∫ η, K_sh ζ η ∂(σ d)‖
          ≤ ∫ η, ‖K_sh ζ η‖ ∂(σ d) := norm_integral_le_integral_norm _
        _ ≤ ∫ η, (C_sdg * L_v * R ^ (-((d : ℝ) - 1))) * ‖ζ.1 - η.1‖ ^ (-((d : ℝ) - 1)) ∂(σ d) := by
            refine integral_mono (hKsh_int1 ζ).norm
              ((newton_shell_inner hd (x := ζ.1) (norm_sphere_val ζ).le).1.const_mul _) fun η => ?_
            rw [Real.norm_eq_abs]; exact hKsh_dom ζ η
        _ = C_sdg * L_v * R ^ (-((d : ℝ) - 1)) := by
            rw [integral_const_mul, (newton_shell_inner hd (x := ζ.1) (norm_sphere_val ζ).le).2, mul_one]
    have hae : AEStronglyMeasurable (fun ζ => ∫ η, K_sh ζ η ∂(σ d)) (σ d) :=
      hKsh_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    exact Integrable.of_bound hae (C_sdg * L_v * R ^ (-((d : ℝ) - 1))) (Eventually.of_forall hbound)
  exact ⟨hKsh_int1, hKsh_int2, hKsh_int_out⟩

private lemma eaMicroPush_lipschitz_of_smooth {d : ℕ} (hd : 2 ≤ d)
    (U : E d ≃ₗᵢ[ℝ] E d) {R T : ℝ} (hR : 0 < R) (hT_pos : 0 < T) (hT_le : T ≤ R / 16)
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0) :
    ∃ L_v ≥ 0, (∀ ζ η : Sphere d, ‖eaMicroPush d hd U R w ζ - eaMicroPush d hd U R w η‖ ≤ L_v * ‖ζ.1 - η.1‖) ∧
      Continuous (eaMicroPush d hd U R w) := by
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Ed d) T).exists_bound_of_continuousOn hw.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Ed d) T).exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C_lip, hClip_pos, hlip⟩ := eaMicroPush_lipschitz d hd
  have hM0_nn : 0 ≤ max M0 0 := le_max_right _ _
  have hM1_nn : 0 ≤ max M1 0 := le_max_right _ _
  have hev0 : ∀ u : Ed d, T < ‖u‖ → w =ᶠ[𝓝 u] 0 := fun u hu =>
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hu) fun z hz => hw_supp z hz.le
  have h0_bd : ∀ u : Ed d, ‖w u‖ ≤ max M0 0 := fun u => by
    by_cases hu : ‖u‖ ≤ T
    · exact (hM0 u (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)).trans (le_max_left _ _)
    · rw [hw_supp u (le_of_not_ge hu), norm_zero]; exact hM0_nn
  have h1_bd : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ max M1 0 := fun u => by
    by_cases hu : ‖u‖ ≤ T
    · exact (hM1 u (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)).trans (le_max_left _ _)
    · rw [(hev0 u (not_le.mp hu)).fderiv_eq, show (0 : Ed d → Ed d) = fun _ => 0 from rfl,
        fderiv_const_apply, norm_zero]; exact hM1_nn
  let L_v : ℝ := C_lip * (max M0 0 + max M1 0 * R)
  have hLv_nn : 0 ≤ L_v := by positivity
  have hv_lip : ∀ ζ η : Sphere d, ‖eaMicroPush d hd U R w ζ - eaMicroPush d hd U R w η‖ ≤ L_v * ‖ζ.1 - η.1‖ :=
    hlip U hR hT_pos hT_le hM0_nn hM1_nn (hw.of_le (by simp)) hw_supp h0_bd h1_bd
  have hv_cont : Continuous (eaMicroPush d hd U R w) := by
    rw [Metric.continuous_iff]; intro ζ ε hε
    refine ⟨ε / (L_v + 1), by positivity, fun η hη => ?_⟩
    rw [dist_eq_norm]
    have hd_eq : dist η ζ = ‖η.1 - ζ.1‖ := rfl
    calc ‖eaMicroPush d hd U R w η - eaMicroPush d hd U R w ζ‖ ≤ L_v * ‖η.1 - ζ.1‖ := hv_lip η ζ
      _ ≤ (L_v + 1) * ‖η.1 - ζ.1‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_v + 1) * (ε / (L_v + 1)) := by
          rw [← hd_eq]; exact mul_lt_mul_of_pos_left hη (by linarith)
      _ = ε := by field_simp [(by linarith : 0 < L_v + 1).ne']
  exact ⟨L_v, hLv_nn, hv_lip, hv_cont⟩

private lemma B_sph_add_split {d N : ℕ} (x : Fin N → Sphere d)
    (K_tot K_sh K_tl : Sphere d → Sphere d → ℝ)
    (hK_eq : ∀ ζ η : Sphere d, K_tot ζ η = K_sh ζ η + K_tl ζ η)
    (hsh1 : ∀ ζ, Integrable (fun η => K_sh ζ η) (σ d))
    (hsh2 : ∀ η, Integrable (fun ζ => K_sh ζ η) (σ d))
    (hsh_out : Integrable (fun ζ => ∫ η, K_sh ζ η ∂(σ d)) (σ d))
    (htl1 : ∀ ζ, Integrable (fun η => K_tl ζ η) (σ d))
    (htl2 : ∀ η, Integrable (fun ζ => K_tl ζ η) (σ d))
    (htl_out : Integrable (fun ζ => ∫ η, K_tl ζ η ∂(σ d)) (σ d)) :
    (∑ i : Fin N, ∑ j : Fin N, K_tot (x i) (x j)) -
      (N : ℝ) * (∑ i : Fin N, ∫ η : Sphere d, K_tot (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K_tot ζ (x j) ∂(σ d)) +
      (N : ℝ) ^ 2 * ∫ ζ : Sphere d, ∫ η : Sphere d, K_tot ζ η ∂(σ d) ∂(σ d) =
    ((∑ i : Fin N, ∑ j : Fin N, K_sh (x i) (x j)) -
      (N : ℝ) * (∑ i : Fin N, ∫ η : Sphere d, K_sh (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K_sh ζ (x j) ∂(σ d)) +
      (N : ℝ) ^ 2 * ∫ ζ : Sphere d, ∫ η : Sphere d, K_sh ζ η ∂(σ d) ∂(σ d)) +
    ((∑ i : Fin N, ∑ j : Fin N, K_tl (x i) (x j)) -
      (N : ℝ) * (∑ i : Fin N, ∫ η : Sphere d, K_tl (x i) η ∂(σ d)) -
      (N : ℝ) * (∑ j : Fin N, ∫ ζ : Sphere d, K_tl ζ (x j) ∂(σ d)) +
      (N : ℝ) ^ 2 * ∫ ζ : Sphere d, ∫ η : Sphere d, K_tl ζ η ∂(σ d) ∂(σ d)) := by
  have hs1 : ∑ i : Fin N, ∑ j : Fin N, K_tot (x i) (x j) =
      (∑ i : Fin N, ∑ j : Fin N, K_sh (x i) (x j)) + ∑ i : Fin N, ∑ j : Fin N, K_tl (x i) (x j) := by
    simp_rw [hK_eq, Finset.sum_add_distrib]
  have hs2 : ∑ i : Fin N, ∫ η : Sphere d, K_tot (x i) η ∂(σ d) =
      (∑ i : Fin N, ∫ η : Sphere d, K_sh (x i) η ∂(σ d)) +
        ∑ i : Fin N, ∫ η : Sphere d, K_tl (x i) η ∂(σ d) := by
    have h : ∀ i : Fin N, ∫ η : Sphere d, K_tot (x i) η ∂(σ d) =
        (∫ η : Sphere d, K_sh (x i) η ∂(σ d)) + ∫ η : Sphere d, K_tl (x i) η ∂(σ d) := fun i => by
      simp_rw [hK_eq]; exact integral_add (hsh1 (x i)) (htl1 (x i))
    simp_rw [h, Finset.sum_add_distrib]
  have hs3 : ∑ j : Fin N, ∫ ζ : Sphere d, K_tot ζ (x j) ∂(σ d) =
      (∑ j : Fin N, ∫ ζ : Sphere d, K_sh ζ (x j) ∂(σ d)) +
        ∑ j : Fin N, ∫ ζ : Sphere d, K_tl ζ (x j) ∂(σ d) := by
    have h : ∀ j : Fin N, ∫ ζ : Sphere d, K_tot ζ (x j) ∂(σ d) =
        (∫ ζ : Sphere d, K_sh ζ (x j) ∂(σ d)) + ∫ ζ : Sphere d, K_tl ζ (x j) ∂(σ d) := fun j => by
      simp_rw [hK_eq]; exact integral_add (hsh2 (x j)) (htl2 (x j))
    simp_rw [h, Finset.sum_add_distrib]
  have hs4 : ∫ ζ : Sphere d, ∫ η : Sphere d, K_tot ζ η ∂(σ d) ∂(σ d) =
      (∫ ζ : Sphere d, ∫ η : Sphere d, K_sh ζ η ∂(σ d) ∂(σ d)) +
        ∫ ζ : Sphere d, ∫ η : Sphere d, K_tl ζ η ∂(σ d) ∂(σ d) := by
    have h : ∀ ζ : Sphere d, ∫ η : Sphere d, K_tot ζ η ∂(σ d) =
        (∫ η : Sphere d, K_sh ζ η ∂(σ d)) + ∫ η : Sphere d, K_tl ζ η ∂(σ d) := fun ζ => by
      simp_rw [hK_eq]; exact integral_add (hsh1 ζ) (htl1 ζ)
    simp_rw [h]; exact integral_add hsh_out htl_out
  rw [hs1, hs2, hs3, hs4]; ring

private lemma integrable_of_continuous_sphere_prod {d : ℕ} {K : Sphere d → Sphere d → ℝ}
    (hK : Continuous (Function.uncurry K)) :
    (∀ ζ : Sphere d, Integrable (fun η => K ζ η) (σ d)) ∧
    (∀ η : Sphere d, Integrable (fun ζ => K ζ η) (σ d)) ∧
    Integrable (fun ζ => ∫ η, K ζ η ∂(σ d)) (σ d) := by
  refine ⟨fun ζ => continuous_integrable_sphere (hK.comp (continuous_const.prodMk continuous_id)),
    fun η => continuous_integrable_sphere (hK.comp (continuous_id.prodMk continuous_const)), ?_⟩
  exact (hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integral_prod_left

private lemma continuous_K_tl {d : ℕ} (hd : 2 ≤ d) {R L : ℝ} (hL : 0 < L)
    {v : Sphere d → E d} (hv_cont : Continuous v) :
    Continuous (Function.uncurry fun ζ η : Sphere d =>
      fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L) (R • (ζ.1 - η.1)) (v ζ - v η)) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hbasis : ∀ u : E d, u = ∑ a : Fin (d + 1), u.ofLp a • EuclideanSpace.single a (1 : ℝ) := fun u => by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hcd := (tailKVec_contDiff (m := d + 1) hs_pos hL).continuous_fderiv (by simp)
  have harg : Continuous (fun p : Sphere d × Sphere d => R • (p.1.1 - p.2.1)) :=
    (continuous_const (y := R)).smul
      ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd))
  have hterm : ∀ a : Fin (d + 1), Continuous (fun p : Sphere d × Sphere d =>
      fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L) (R • (p.1.1 - p.2.1)) (EuclideanSpace.single a (1 : ℝ)) *
        ((v p.1).ofLp a - (v p.2).ofLp a)) := fun a =>
    (((hcd.comp harg).clm_apply continuous_const)).mul
      (((PiLp.continuous_apply 2 _ a).comp (hv_cont.comp continuous_fst)).sub
        ((PiLp.continuous_apply 2 _ a).comp (hv_cont.comp continuous_snd)))
  have hsum_c : ∀ s : Finset (Fin (d + 1)), Continuous (fun p : Sphere d × Sphere d =>
      ∑ a ∈ s, fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L) (R • (p.1.1 - p.2.1))
        (EuclideanSpace.single a (1 : ℝ)) * ((v p.1).ofLp a - (v p.2).ofLp a)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
  have heq : Function.uncurry (fun ζ η : Sphere d =>
        fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L) (R • (ζ.1 - η.1)) (v ζ - v η)) =
      fun p : Sphere d × Sphere d =>
        ∑ a : Fin (d + 1), fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L) (R • (p.1.1 - p.2.1))
          (EuclideanSpace.single a (1 : ℝ)) * ((v p.1).ofLp a - (v p.2).ofLp a) := by
    funext ⟨ζ, η⟩; dsimp only [Function.uncurry]
    conv_lhs => rw [hbasis (v ζ - v η)]
    rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul, WithLp.ofLp_sub, Pi.sub_apply, mul_comm]
  rw [heq]; exact hsum_c Finset.univ

/-- Exact split of the Newtonian first-variation form `B_sph` into its short-range part
(`shortKDeriv`) and smooth tail part (`B_sph_smooth (fderiv tailKVec)`). -/
theorem B_sph_split_tail_short {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {x : Fin N → Sphere d} (_hx : IsNewtonMinimizer d N x)
    (U : E d ≃ₗᵢ[ℝ] E d) {T L : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ R_scale d N / 16) (hL : 0 < L)
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_supp : ∀ u : Ed d, T ≤ ‖u‖ → w u = 0) :
    B_sph d N x (eaMicroPush d hd U (R_scale d N) w)
      (fun r => -((d : ℝ) - 1) * r ^ (-((d : ℝ) - 1) - 1)) =
    B_sph d N x (eaMicroPush d hd U (R_scale d N) w) (shortKDeriv ((d : ℝ) - 1) L) +
    B_sph_smooth d N x (eaMicroPush d hd U (R_scale d N) w)
      (fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L)) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  let R : ℝ := R_scale d N
  have hR : 0 < R := R_scale_pos (by omega)
  have hR1 : 1 ≤ R := R_scale_ge_one (by omega)
  let v : Sphere d → E d := eaMicroPush d hd U R w
  obtain ⟨L_v, hLv_nn, hv_lip, hv_cont⟩ := eaMicroPush_lipschitz_of_smooth hd U hR hT_pos hT_le hw hw_supp
  let K_tot : Sphere d → Sphere d → ℝ := fun ζ η =>
    if ζ = η then 0 else
      (-((d : ℝ) - 1) * (R * ‖ζ.1 - η.1‖) ^ (-((d : ℝ) - 1) - 1) / (R * ‖ζ.1 - η.1‖)) *
        inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
  let K_sh : Sphere d → Sphere d → ℝ := fun ζ η =>
    if ζ = η then 0 else
      (shortKDeriv ((d : ℝ) - 1) L (R * ‖ζ.1 - η.1‖) / (R * ‖ζ.1 - η.1‖)) *
        inner ℝ (R • (ζ.1 - η.1)) (v ζ - v η)
  let K_tl : Sphere d → Sphere d → ℝ := fun ζ η =>
    fderiv ℝ (tailKVec (d + 1) ((d : ℝ) - 1) L) (R • (ζ.1 - η.1)) (v ζ - v η)
  have hK_eq : ∀ ζ η : Sphere d, K_tot ζ η = K_sh ζ η + K_tl ζ η := fun ζ η => by
    by_cases hζη : ζ = η
    · subst hζη; simp [K_tot, K_sh, K_tl]
    · have hne : R • (ζ.1 - η.1) ≠ 0 := smul_ne_zero hR.ne' (sub_ne_zero.mpr (fun h => hζη (Subtype.ext h)))
      have hnorm : ‖R • (ζ.1 - η.1)‖ = R * ‖ζ.1 - η.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      have hr_pos : 0 < R * ‖ζ.1 - η.1‖ := by rw [← hnorm]; exact norm_pos_iff.mpr hne
      have hfd := fderiv_radial_eq (φ := tailK ((d : ℝ) - 1) L) (f := tailKVec (d + 1) ((d : ℝ) - 1) L)
        (fun _ => rfl) hne (by rw [hnorm]; exact hasDerivAt_tailK hs_pos hL hr_pos) (v ζ - v η)
      rw [hnorm] at hfd
      dsimp [K_tot, K_sh, K_tl]; simp only [hζη, ↓reduceIte]; rw [hfd]; ring
  obtain ⟨hKtl_int1, hKtl_int2, hKtl_int_out⟩ :=
    integrable_of_continuous_sphere_prod (continuous_K_tl hd hL hv_cont)
  obtain ⟨hKsh_int1, hKsh_int2, hKsh_int_out⟩ := K_sh_integrable_of_lipschitz hd hR1 hL hLv_nn hv_lip
  unfold B_sph B_sph_smooth
  exact B_sph_add_split x K_tot K_sh K_tl hK_eq hKsh_int1 hKsh_int2 hKsh_int_out hKtl_int1 hKtl_int2 hKtl_int_out

/-! ### Section 2: Differentiation Under Sphere Integrals and Coordinatewise Operator Norms -/

/-- Norm of a linear functional on `E d` via coordinate basis evaluations. -/
lemma opNorm_clm_real_le_basis {d : ℕ} (L : E d →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a : Fin (d + 1), |L (EuclideanSpace.single a 1)| ≤ M) :
    ‖L‖ ≤ ((d + 1 : ℕ) : ℝ) * M := by
  refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v => ?_
  have hv : v = ∑ a : Fin (d + 1), v.ofLp a • EuclideanSpace.single a (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hLv : L v = ∑ a : Fin (d + 1), v.ofLp a * L (EuclideanSpace.single a 1) := by
    conv_lhs => rw [hv]
    rw [map_sum]; refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  rw [Real.norm_eq_abs, hLv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : Fin (d + 1), |v.ofLp a * L (EuclideanSpace.single a 1)|
      ≤ ∑ _a : Fin (d + 1), ‖v‖ * M := Finset.sum_le_sum fun a _ => by
          rw [abs_mul]
          have h1 : |v.ofLp a| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v a
          exact mul_le_mul h1 (h a) (abs_nonneg _) (norm_nonneg v)
    _ = ((d + 1 : ℕ) : ℝ) * M * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Norm of a 2-multilinear form on `E d` via coordinate basis evaluations. -/
lemma opNorm_cmm2_real_le_basis {d : ℕ} (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E d) ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ a b : Fin (d + 1), |B ![EuclideanSpace.single a 1, EuclideanSpace.single b 1]| ≤ M) :
    ‖B‖ ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * M := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
  have hm0 : m 0 = ∑ a : Fin (d + 1), (m 0).ofLp a • EuclideanSpace.single a (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hm1 : m 1 = ∑ b : Fin (d + 1), (m 1).ofLp b • EuclideanSpace.single b (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hm_eq : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
  have hBm : B m = ∑ a : Fin (d + 1), ∑ b : Fin (d + 1),
      (m 0).ofLp a * (m 1).ofLp b * B ![EuclideanSpace.single a 1, EuclideanSpace.single b 1] := by
    conv_lhs => rw [hm_eq, hm0]
    have h0 : ∀ s : Finset (Fin (d + 1)),
        B ![∑ a ∈ s, (m 0).ofLp a • EuclideanSpace.single a (1 : ℝ), m 1] =
        ∑ a ∈ s, (m 0).ofLp a * B ![EuclideanSpace.single a (1 : ℝ), m 1] := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact B.map_coord_zero (0 : Fin 2) rfl
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hadd := B.map_update_add ![0, m 1] (0 : Fin 2)
          ((m 0).ofLp a • EuclideanSpace.single a (1 : ℝ))
          (∑ i ∈ s, (m 0).ofLp i • EuclideanSpace.single i (1 : ℝ))
        have hsmul := B.map_update_smul ![0, m 1] (0 : Fin 2)
          ((m 0).ofLp a) (EuclideanSpace.single a (1 : ℝ))
        have hu1 : Function.update ![0, m 1] (0 : Fin 2)
            ((m 0).ofLp a • EuclideanSpace.single a 1 + ∑ i ∈ s, (m 0).ofLp i • EuclideanSpace.single i 1) =
            ![(m 0).ofLp a • EuclideanSpace.single a 1 + ∑ i ∈ s, (m 0).ofLp i • EuclideanSpace.single i 1, m 1] := by
          ext i; fin_cases i <;> rfl
        have hu2 : Function.update ![0, m 1] (0 : Fin 2) ((m 0).ofLp a • EuclideanSpace.single a 1) =
            ![(m 0).ofLp a • EuclideanSpace.single a 1, m 1] := by ext i; fin_cases i <;> rfl
        have hu3 : Function.update ![0, m 1] (0 : Fin 2) (∑ i ∈ s, (m 0).ofLp i • EuclideanSpace.single i 1) =
            ![∑ i ∈ s, (m 0).ofLp i • EuclideanSpace.single i 1, m 1] := by ext i; fin_cases i <;> rfl
        have hu4 : Function.update ![0, m 1] (0 : Fin 2) (EuclideanSpace.single a 1) =
            ![EuclideanSpace.single a 1, m 1] := by ext i; fin_cases i <;> rfl
        rw [hu1, hu2, hu3] at hadd; rw [hu2, hu4, smul_eq_mul] at hsmul
        rw [hadd, hsmul, ih]
    rw [h0 Finset.univ]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_lhs => rw [hm1]
    have h1 : ∀ s : Finset (Fin (d + 1)),
        B ![EuclideanSpace.single a (1 : ℝ), ∑ b ∈ s, (m 1).ofLp b • EuclideanSpace.single b (1 : ℝ)] =
        ∑ b ∈ s, (m 1).ofLp b * B ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact B.map_coord_zero (1 : Fin 2) rfl
      | @insert b s hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb]
        have hadd := B.map_update_add ![EuclideanSpace.single a (1 : ℝ), 0] (1 : Fin 2)
          ((m 1).ofLp b • EuclideanSpace.single b (1 : ℝ))
          (∑ i ∈ s, (m 1).ofLp i • EuclideanSpace.single i (1 : ℝ))
        have hsmul := B.map_update_smul ![EuclideanSpace.single a (1 : ℝ), 0] (1 : Fin 2)
          ((m 1).ofLp b) (EuclideanSpace.single b (1 : ℝ))
        have hu1 : Function.update ![EuclideanSpace.single a (1 : ℝ), 0] (1 : Fin 2)
            ((m 1).ofLp b • EuclideanSpace.single b (1 : ℝ) + ∑ i ∈ s, (m 1).ofLp i • EuclideanSpace.single i (1 : ℝ)) =
            ![EuclideanSpace.single a (1 : ℝ), (m 1).ofLp b • EuclideanSpace.single b (1 : ℝ) + ∑ i ∈ s, (m 1).ofLp i • EuclideanSpace.single i (1 : ℝ)] := by
          ext i; fin_cases i <;> rfl
        have hu2 : Function.update ![EuclideanSpace.single a (1 : ℝ), 0] (1 : Fin 2) ((m 1).ofLp b • EuclideanSpace.single b (1 : ℝ)) =
            ![EuclideanSpace.single a (1 : ℝ), (m 1).ofLp b • EuclideanSpace.single b (1 : ℝ)] := by ext i; fin_cases i <;> rfl
        have hu3 : Function.update ![EuclideanSpace.single a (1 : ℝ), 0] (1 : Fin 2) (∑ i ∈ s, (m 1).ofLp i • EuclideanSpace.single i (1 : ℝ)) =
            ![EuclideanSpace.single a (1 : ℝ), ∑ i ∈ s, (m 1).ofLp i • EuclideanSpace.single i (1 : ℝ)] := by ext i; fin_cases i <;> rfl
        have hu4 : Function.update ![EuclideanSpace.single a (1 : ℝ), 0] (1 : Fin 2) (EuclideanSpace.single b (1 : ℝ)) =
            ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)] := by ext i; fin_cases i <;> rfl
        rw [hu1, hu2, hu3] at hadd; rw [hu2, hu4, smul_eq_mul] at hsmul
        rw [hadd, hsmul, ih]
    rw [h1 Finset.univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm
  rw [Real.norm_eq_abs, hBm, Fin.prod_univ_two]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : Fin (d + 1), |∑ b : Fin (d + 1), (m 0).ofLp a * (m 1).ofLp b *
          B ![EuclideanSpace.single a 1, EuclideanSpace.single b 1]|
      ≤ ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), |(m 0).ofLp a * (m 1).ofLp b *
          B ![EuclideanSpace.single a 1, EuclideanSpace.single b 1]| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin (d + 1), ∑ _b : Fin (d + 1), ‖m 0‖ * ‖m 1‖ * M := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_mul]
        have h0 : |(m 0).ofLp a| ≤ ‖m 0‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (m 0) a
        have h1 : |(m 1).ofLp b| ≤ ‖m 1‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (m 1) b
        exact mul_le_mul (mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _)) (h a b) (abs_nonneg _) (by positivity)
    _ = ((d + 1 : ℕ) : ℝ) ^ 2 * M * (‖m 0‖ * ‖m 1‖) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integral_sphere_coord_fderiv {d : ℕ} {K : E d → E d → ℝ}
    (hK_cd : ∀ η : E d, ContDiff ℝ 2 (fun y => K y η))
    (hK1_cont : Continuous (fun p : E d × E d => fderiv ℝ (fun y => K y p.2) p.1))
    (hK2_cont : Continuous (fun p : E d × E d => iteratedFDeriv ℝ 2 (fun y => K y p.2) p.1))
    (a : Fin (d + 1)) :
    let F_a : E d → ℝ := fun y =>
      ∫ η : Sphere d, fderiv ℝ (fun z => K z η.1) y (EuclideanSpace.single a (1 : ℝ)) ∂(σ d)
    let H_a : Fin (d + 1) → E d → E d → ℝ := fun b y η =>
      iteratedFDeriv ℝ 2 (fun w => K w η) y ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single a (1 : ℝ)]
    let proj : Fin (d + 1) → (E d →L[ℝ] ℝ) := fun b => EuclideanSpace.proj b
    (∀ y₀ : E d, HasFDerivAt F_a
      (∑ b : Fin (d + 1), (∫ η : Sphere d, H_a b y₀ η.1 ∂(σ d)) • proj b) y₀) ∧
    ContDiff ℝ 1 F_a ∧
    (∀ b : Fin (d + 1), Continuous (Function.uncurry (H_a b))) := by
  intro F_a H_a proj
  let ea : E d := EuclideanSpace.single a (1 : ℝ)
  have hbasis : ∀ v : E d, v = ∑ b : Fin (d + 1), v.ofLp b • EuclideanSpace.single b (1 : ℝ) := fun v => by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hL_decomp : ∀ L : E d →L[ℝ] ℝ,
      L = ∑ b : Fin (d + 1), (L (EuclideanSpace.single b (1 : ℝ))) • proj b := fun L => by
    ext v
    conv_lhs => rw [hbasis v]
    rw [map_sum]; simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hH_cont : ∀ b : Fin (d + 1), Continuous (Function.uncurry (H_a b)) := fun b =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E d) ℝ
      ![EuclideanSpace.single b (1 : ℝ), ea]).continuous.comp hK2_cont
  have hF_fd : ∀ y₀ : E d, HasFDerivAt F_a
      (∑ b : Fin (d + 1), (∫ η : Sphere d, H_a b y₀ η.1 ∂(σ d)) • proj b) y₀ := fun y₀ => by
    let G_a : E d → E d → (E d →L[ℝ] ℝ) := fun y η => ∑ b : Fin (d + 1), H_a b y η • proj b
    have hGa_cont : Continuous (Function.uncurry G_a) := by
      have hsum_c : ∀ s : Finset (Fin (d + 1)),
          Continuous (fun p : E d × E d => ∑ b ∈ s, H_a b p.1 p.2 • proj b) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert b s hb ih =>
          simp_rw [Finset.sum_insert hb]
          exact ((hH_cont b).smul continuous_const).add ih
      exact hsum_c Finset.univ
    obtain ⟨M2, hM2⟩ := ((isCompact_closedBall y₀ 1).prod (isCompact_sphere (0 : E d) 1)).exists_bound_of_continuousOn
      hK2_cont.continuousOn
    have hGa_bd : ∀ y ∈ Metric.ball y₀ 1, ∀ η : Sphere d, ‖G_a y η.1‖ ≤ ((d + 1 : ℕ) : ℝ) * max M2 0 := fun y hy η => by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ b : Fin (d + 1), ‖H_a b y η.1 • proj b‖
          ≤ ∑ _b : Fin (d + 1), max M2 0 := Finset.sum_le_sum fun b _ => by
            rw [norm_smul, Real.norm_eq_abs]
            have hpr : ‖proj b‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                change ‖v.ofLp b‖ ≤ 1 * ‖v‖; rw [one_mul]; exact PiLp.norm_apply_le v b
            have hH : |H_a b y η.1| ≤ max M2 0 := by
              have h1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 (fun w => K w η.1) y)
                ![EuclideanSpace.single b (1 : ℝ), ea]
              have h2 : ‖![EuclideanSpace.single b (1 : ℝ), ea] 0‖ * ‖![EuclideanSpace.single b (1 : ℝ), ea] 1‖ = 1 := by
                simp [ea]
              simp only [Real.norm_eq_abs, Fin.prod_univ_two] at h1
              rw [h2, mul_one] at h1
              exact h1.trans ((hM2 (y, η.1) ⟨Metric.ball_subset_closedBall hy,
                by rw [mem_sphere_zero_iff_norm]; exact norm_sphere_val η⟩).trans (le_max_left _ _))
            exact (mul_le_mul hH hpr (norm_nonneg _) (le_max_right _ _)).trans_eq (mul_one _)
        _ = ((d + 1 : ℕ) : ℝ) * max M2 0 := by simp
    have hpt_fd : ∀ (η : Sphere d) (y : E d),
        HasFDerivAt (fun z => fderiv ℝ (fun w => K w η.1) z ea) (G_a y η.1) y := fun η y => by
      have h1 := (ContinuousLinearMap.apply ℝ ℝ ea).hasFDerivAt.comp y
        (((hK_cd η.1).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero y).hasFDerivAt
      refine h1.congr_fderiv ?_
      rw [hL_decomp ((ContinuousLinearMap.apply ℝ ℝ ea).comp (fderiv ℝ (fderiv ℝ (fun w => K w η.1)) y))]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      change fderiv ℝ (fderiv ℝ (fun w => K w η.1)) y (EuclideanSpace.single b (1 : ℝ)) ea = H_a b y η.1
      exact (iteratedFDeriv_two_apply (𝕜 := ℝ) (f := fun w => K w η.1) y
        ![EuclideanSpace.single b (1 : ℝ), ea]).symm
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := σ d)
      (F := fun y (η : Sphere d) => fderiv ℝ (fun z => K z η.1) y ea)
      (F' := fun y (η : Sphere d) => G_a y η.1)
      (x₀ := y₀) (s := Metric.ball y₀ 1) (bound := fun _ => ((d + 1 : ℕ) : ℝ) * max M2 0)
      (Metric.ball_mem_nhds y₀ zero_lt_one)
      (Eventually.of_forall fun y =>
        ((hK1_cont.comp (continuous_const.prodMk continuous_subtype_val)).clm_apply continuous_const).aestronglyMeasurable)
      (continuous_integrable_sphere
        ((hK1_cont.comp (continuous_const.prodMk continuous_subtype_val)).clm_apply continuous_const))
      ((hGa_cont.comp (continuous_const.prodMk continuous_subtype_val)).aestronglyMeasurable)
      (Eventually.of_forall fun η y hy => hGa_bd y hy η)
      (integrable_const _)
      (Eventually.of_forall fun η y _ => hpt_fd η y)
    have hint_eq : ∫ η : Sphere d, G_a y₀ η.1 ∂(σ d) =
        ∑ b : Fin (d + 1), (∫ η : Sphere d, H_a b y₀ η.1 ∂(σ d)) • proj b := by
      dsimp only [G_a]
      rw [integral_finsetSum Finset.univ (f := fun b (η : Sphere d) => H_a b y₀ η.1 • proj b)
        fun b _ => (((hH_cont b).comp (continuous_const.prodMk continuous_subtype_val)).smul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_congr rfl fun b _ => integral_smul_const _ _
    rwa [hint_eq] at hfd
  have hHint_cont : ∀ b : Fin (d + 1), Continuous (fun y : E d => ∫ η : Sphere d, H_a b y η.1 ∂(σ d)) := fun b => by
    refine continuous_iff_continuousAt.mpr fun y₀ => ?_
    obtain ⟨M_ab, hM_ab⟩ := ((isCompact_closedBall y₀ 1).prod (isCompact_sphere (0 : E d) 1)).exists_bound_of_continuousOn
      (hH_cont b).continuousOn
    refine continuousAt_of_dominated
      (F := fun y (η : Sphere d) => H_a b y η.1)
      (bound := fun _ => max M_ab 0)
      (Eventually.of_forall fun y =>
        ((hH_cont b).comp (continuous_const.prodMk continuous_subtype_val)).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds y₀ zero_lt_one) fun y hy =>
        Eventually.of_forall fun η =>
          (hM_ab (y, η.1) ⟨Metric.ball_subset_closedBall hy, by rw [mem_sphere_zero_iff_norm]; exact norm_sphere_val η⟩).trans
            (le_max_left _ _))
      (integrable_const _)
      (Eventually.of_forall fun η =>
        ((hH_cont b).comp (continuous_id.prodMk continuous_const)).continuousAt)
  have hF_cd1 : ContDiff ℝ 1 F_a := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun y => (hF_fd y).differentiableAt, ?_⟩
    have heq : fderiv ℝ F_a = fun y => ∑ b : Fin (d + 1), (∫ η : Sphere d, H_a b y η.1 ∂(σ d)) • proj b :=
      funext fun y => (hF_fd y).fderiv
    rw [heq]
    have hsum_c : ∀ s : Finset (Fin (d + 1)),
        Continuous (fun y : E d => ∑ b ∈ s, (∫ η : Sphere d, H_a b y η.1 ∂(σ d)) • proj b) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert b s hb ih =>
        simp_rw [Finset.sum_insert hb]
        exact ((hHint_cont b).smul continuous_const).add ih
    exact hsum_c Finset.univ
  exact ⟨hF_fd, hF_cd1, hH_cont⟩

/-- Differentiating `y ↦ ∫ η, K y η.1 ∂(σ d)` twice under the integral sign on compact `Sphere d`,
when `K : E d → E d → ℝ` is smooth in `y` with jointly continuous derivatives up to order 2. -/
private lemma integral_sphere_contDiff_two {d : ℕ} {K : E d → E d → ℝ}
    (hK_cd : ∀ η : E d, ContDiff ℝ 2 (fun y => K y η))
    (hK0_cont : Continuous (Function.uncurry K))
    (hK1_cont : Continuous (fun p : E d × E d => fderiv ℝ (fun y => K y p.2) p.1))
    (hK2_cont : Continuous (fun p : E d × E d => iteratedFDeriv ℝ 2 (fun y => K y p.2) p.1)) :
    let I : E d → ℝ := fun y => ∫ η : Sphere d, K y η.1 ∂(σ d)
    ContDiff ℝ 2 I ∧
    (∀ y v : E d, fderiv ℝ I y v = ∫ η : Sphere d, fderiv ℝ (fun z => K z η.1) y v ∂(σ d)) ∧
    (∀ y v1 v2 : E d, iteratedFDeriv ℝ 2 I y ![v1, v2] =
      ∫ η : Sphere d, iteratedFDeriv ℝ 2 (fun z => K z η.1) y ![v1, v2] ∂(σ d)) := by
  intro I
  have hI_fd : ∀ y₀ : E d, HasFDerivAt I
      (∫ η : Sphere d, fderiv ℝ (fun z => K z η.1) y₀ ∂(σ d)) y₀ := fun y₀ => by
    obtain ⟨M1, hM1⟩ := ((isCompact_closedBall y₀ 1).prod (isCompact_sphere (0 : E d) 1)).exists_bound_of_continuousOn
      hK1_cont.continuousOn
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := σ d)
      (F := fun y (η : Sphere d) => K y η.1)
      (F' := fun y (η : Sphere d) => fderiv ℝ (fun z => K z η.1) y)
      (x₀ := y₀) (s := Metric.ball y₀ 1) (bound := fun _ => max M1 0)
      (Metric.ball_mem_nhds y₀ zero_lt_one)
      (Eventually.of_forall fun y =>
        (hK0_cont.comp (continuous_const.prodMk continuous_subtype_val)).aestronglyMeasurable)
      (continuous_integrable_sphere (hK0_cont.comp (continuous_const.prodMk continuous_subtype_val)))
      ((hK1_cont.comp (continuous_const.prodMk continuous_subtype_val)).aestronglyMeasurable)
      (Eventually.of_forall fun η y hy =>
        (hM1 (y, η.1) ⟨Metric.ball_subset_closedBall hy, by rw [mem_sphere_zero_iff_norm]; exact norm_sphere_val η⟩).trans
          (le_max_left _ _))
      (integrable_const _)
      (Eventually.of_forall fun η y _ => ((hK_cd η.1).differentiable (by norm_num) y).hasFDerivAt)
    exact h
  have hI_fd_eq : ∀ y : E d, fderiv ℝ I y = ∫ η : Sphere d, fderiv ℝ (fun z => K z η.1) y ∂(σ d) :=
    fun y => (hI_fd y).fderiv
  have hI_fd_apply : ∀ y v : E d, fderiv ℝ I y v = ∫ η : Sphere d, fderiv ℝ (fun z => K z η.1) y v ∂(σ d) := fun y v => by
    rw [hI_fd_eq y]
    have hint : Integrable (fun η : Sphere d => fderiv ℝ (fun z => K z η.1) y) (σ d) :=
      (hK1_cont.comp (continuous_const.prodMk continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact ContinuousLinearMap.integral_apply hint v
  have hbasis : ∀ v : E d, v = ∑ a : Fin (d + 1), v.ofLp a • EuclideanSpace.single a (1 : ℝ) := fun v => by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  let proj : Fin (d + 1) → (E d →L[ℝ] ℝ) := fun a => EuclideanSpace.proj a
  have hL_decomp : ∀ L : E d →L[ℝ] ℝ,
      L = ∑ a : Fin (d + 1), (L (EuclideanSpace.single a (1 : ℝ))) • proj a := fun L => by
    ext v
    conv_lhs => rw [hbasis v]
    rw [map_sum]; simp only [sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  let F_coord : Fin (d + 1) → E d → ℝ := fun a y =>
    ∫ η : Sphere d, fderiv ℝ (fun z => K z η.1) y (EuclideanSpace.single a (1 : ℝ)) ∂(σ d)
  let H_coord : Fin (d + 1) → Fin (d + 1) → E d → E d → ℝ := fun a b y η =>
    iteratedFDeriv ℝ 2 (fun w => K w η) y ![EuclideanSpace.single b (1 : ℝ), EuclideanSpace.single a (1 : ℝ)]
  have hcoord := fun a : Fin (d + 1) => integral_sphere_coord_fderiv hK_cd hK1_cont hK2_cont a
  have hfderivI_eq : fderiv ℝ I = fun y => ∑ a : Fin (d + 1), F_coord a y • proj a := by
    funext y; rw [hL_decomp (fderiv ℝ I y)]
    refine Finset.sum_congr rfl fun a _ => by rw [hI_fd_apply y (EuclideanSpace.single a (1 : ℝ))]
  have hI_cd2 : ContDiff ℝ 2 I := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨fun y => (hI_fd y).differentiableAt, by simp, ?_⟩
    rw [hfderivI_eq]
    exact ContDiff.sum fun a _ => (hcoord a).2.1.smul contDiff_const
  refine ⟨hI_cd2, hI_fd_apply, fun y v1 v2 => ?_⟩
  rw [iteratedFDeriv_two_apply]
  have hfd2 : HasFDerivAt (fderiv ℝ I)
      (∑ a : Fin (d + 1), (fderiv ℝ (F_coord a) y).smulRight (proj a)) y := by
    rw [hfderivI_eq]
    exact HasFDerivAt.fun_sum fun a _ => ((hcoord a).1 y).differentiableAt.hasFDerivAt.smul_const (proj a)
  rw [hfd2.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hstep : ∀ a : Fin (d + 1), fderiv ℝ (F_coord a) y v1 * proj a v2 =
      ∑ b : Fin (d + 1), (∫ η : Sphere d, H_coord a b y η.1 ∂(σ d)) * (v1.ofLp b * v2.ofLp a) := fun a => by
    rw [((hcoord a).1 y).fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by change _ * v1.ofLp b * v2.ofLp a = _; ring
  rw [Finset.sum_congr rfl fun a _ => hstep a]
  have hInt_all : ∀ a b : Fin (d + 1), Integrable (fun η : Sphere d => H_coord a b y η.1 * (v1.ofLp b * v2.ofLp a)) (σ d) := fun a b =>
    continuous_integrable_sphere ((((hcoord a).2.2 b).comp (continuous_const.prodMk continuous_subtype_val)).mul continuous_const)
  have hrew2 : ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), (∫ η : Sphere d, H_coord a b y η.1 ∂(σ d)) * (v1.ofLp b * v2.ofLp a) =
      ∫ η : Sphere d, ∑ a : Fin (d + 1), ∑ b : Fin (d + 1), H_coord a b y η.1 * (v1.ofLp b * v2.ofLp a) ∂(σ d) := by
    simp_rw [← integral_mul_const]
    have hinner : ∀ a : Fin (d + 1),
        ∑ b : Fin (d + 1), ∫ η : Sphere d, H_coord a b y η.1 * (v1.ofLp b * v2.ofLp a) ∂(σ d) =
        ∫ η : Sphere d, ∑ b : Fin (d + 1), H_coord a b y η.1 * (v1.ofLp b * v2.ofLp a) ∂(σ d) := fun a =>
      (integral_finsetSum Finset.univ fun b _ => hInt_all a b).symm
    simp_rw [hinner]
    exact (integral_finsetSum Finset.univ fun a _ => integrable_finsetSum Finset.univ fun b _ => hInt_all a b).symm
  rw [hrew2]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only [H_coord]
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : fderiv ℝ (fderiv ℝ (fun w => K w η.1)) y v1 v2 =
      ∑ a : Fin (d + 1), (fderiv ℝ (fderiv ℝ (fun w => K w η.1)) y v1 (EuclideanSpace.single a (1 : ℝ))) * v2.ofLp a := by
    conv_lhs => rw [hbasis v2]
    rw [map_sum]; refine Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
  rw [h1]; refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : fderiv ℝ (fderiv ℝ (fun w => K w η.1)) y v1 (EuclideanSpace.single a (1 : ℝ)) =
      ∑ b : Fin (d + 1), (fderiv ℝ (fderiv ℝ (fun w => K w η.1)) y (EuclideanSpace.single b (1 : ℝ))
        (EuclideanSpace.single a (1 : ℝ))) * v1.ofLp b := by
    conv_lhs => rw [hbasis v1]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_apply, smul_eq_mul, mul_comm]
  rw [h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by
    rw [iteratedFDeriv_two_apply]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Differentiating `y ↦ sphDisc d N x (K y)` twice on `E d`. -/
lemma sphDisc_contDiff_two {d N : ℕ} (x : Fin N → Sphere d) {K : E d → E d → ℝ}
    (hK_cd : ∀ η : E d, ContDiff ℝ 2 (fun y => K y η))
    (hK0_cont : Continuous (Function.uncurry K))
    (hK1_cont : Continuous (fun p : E d × E d => fderiv ℝ (fun y => K y p.2) p.1))
    (hK2_cont : Continuous (fun p : E d × E d => iteratedFDeriv ℝ 2 (fun y => K y p.2) p.1)) :
    let H : E d → ℝ := fun y => sphDisc d N x (K y)
    ContDiff ℝ 2 H ∧
    (∀ y v : E d, fderiv ℝ H y v = sphDisc d N x (fun η => fderiv ℝ (fun z => K z η) y v)) ∧
    (∀ y v1 v2 : E d, iteratedFDeriv ℝ 2 H y ![v1, v2] =
      sphDisc d N x (fun η => iteratedFDeriv ℝ 2 (fun z => K z η) y ![v1, v2])) := by
  intro H
  obtain ⟨hI_cd, hI_d1, hI_d2⟩ := integral_sphere_contDiff_two hK_cd hK0_cont hK1_cont hK2_cont
  have hS_cd : ContDiff ℝ 2 (fun y => ∑ j : Fin N, K y (x j).1) :=
    ContDiff.sum fun j _ => hK_cd (x j).1
  have hH_cd : ContDiff ℝ 2 H := hS_cd.sub (contDiff_const.mul hI_cd)
  refine ⟨hH_cd, fun y v => ?_, fun y v1 v2 => ?_⟩
  · have hS_d : HasFDerivAt (fun z => ∑ j : Fin N, K z (x j).1)
        (∑ j : Fin N, fderiv ℝ (fun z => K z (x j).1) y) y :=
      HasFDerivAt.fun_sum fun j _ => ((hK_cd (x j).1).differentiable (by norm_num) y).hasFDerivAt
    have hI_d : HasFDerivAt (fun z => (N : ℝ) * ∫ η : Sphere d, K z η.1 ∂(σ d))
        ((N : ℝ) • fderiv ℝ (fun z => ∫ η : Sphere d, K z η.1 ∂(σ d)) y) y :=
      (hI_cd.differentiable (by norm_num) y).hasFDerivAt.const_mul (N : ℝ)
    have hH_eq : H = (fun z => ∑ j : Fin N, K z (x j).1) - (fun z => (N : ℝ) * ∫ η : Sphere d, K z η.1 ∂(σ d)) := rfl
    rw [hH_eq, (hS_d.sub hI_d).fderiv]
    simp only [sub_apply, sum_apply, smul_apply, smul_eq_mul, hI_d1 y v, sphDisc]
  · have hH_eq : H = (fun y => ∑ j : Fin N, K y (x j).1) - (fun y => (N : ℝ) * ∫ η : Sphere d, K y η.1 ∂(σ d)) := rfl
    rw [hH_eq, iteratedFDeriv_sub_apply (i := 2) hS_cd.contDiffAt (contDiff_const.mul hI_cd).contDiffAt]
    simp only [sub_apply]
    have hS2 : iteratedFDeriv ℝ 2 (fun z => ∑ j : Fin N, K z (x j).1) y ![v1, v2] =
        ∑ j : Fin N, iteratedFDeriv ℝ 2 (fun z => K z (x j).1) y ![v1, v2] := by
      have hsum : ∀ s : Finset (Fin N),
          iteratedFDeriv ℝ 2 (fun z => ∑ j ∈ s, K z (x j).1) y ![v1, v2] =
          ∑ j ∈ s, iteratedFDeriv ℝ 2 (fun z => K z (x j).1) y ![v1, v2] := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty =>
          have h0 : (fun _ : E d => ∑ j ∈ (∅ : Finset (Fin N)), K 0 (x j).1) = 0 := by funext _; simp
          simp only [Finset.sum_empty]
          change iteratedFDeriv ℝ 2 (fun _ : E d => (0 : ℝ)) y ![v1, v2] = 0
          rw [iteratedFDeriv_succ_const]; rfl
        | @insert j s hj ih =>
          have heq : (fun z => ∑ k ∈ insert j s, K z (x k).1) =
              (fun z => K z (x j).1) + (fun z => ∑ k ∈ s, K z (x k).1) := by
            funext z; exact Finset.sum_insert hj
          rw [heq, iteratedFDeriv_add_apply (i := 2) (hK_cd (x j).1).contDiffAt
            (ContDiff.sum fun k _ => hK_cd (x k).1).contDiffAt, add_apply, ih,
            Finset.sum_insert hj]
      exact hsum Finset.univ
    have hI2 : iteratedFDeriv ℝ 2 (fun z => (N : ℝ) * ∫ η : Sphere d, K z η.1 ∂(σ d)) y ![v1, v2] =
        (N : ℝ) * iteratedFDeriv ℝ 2 (fun z => ∫ η : Sphere d, K z η.1 ∂(σ d)) y ![v1, v2] := by
      have h := iteratedFDeriv_const_smul_apply (f := fun z => ∫ η : Sphere d, K z η.1 ∂(σ d))
        (a := (N : ℝ)) (x := y) (i := 2) hI_cd.contDiffAt
      change iteratedFDeriv ℝ 2 ((N : ℝ) • fun z => ∫ η : Sphere d, K z η.1 ∂(σ d)) y ![v1, v2] = _
      rw [h]; rfl
    rw [hS2, hI2, hI_d2 y v1 v2]; rfl

/-! ### Section 3: Derivative Bounds for Translation-Invariant Radial Covector Kernels -/

private lemma norm_iteratedFDeriv_iteratedFDeriv_eq {d : ℕ} (k q : ℕ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E d → F) (x : E d) :
    ‖iteratedFDeriv ℝ q (iteratedFDeriv ℝ k g) x‖ = ‖iteratedFDeriv ℝ (k + q) g x‖ := by
  induction k generalizing F with
  | zero =>
    have h0 : iteratedFDeriv ℝ 0 g = (continuousMultilinearCurryFin0 ℝ (E d) F).symm ∘ g := by
      funext z; ext m; simp [continuousMultilinearCurryFin0_symm_apply]
    rw [h0, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, zero_add]
  | succ k ih =>
    have h1 : iteratedFDeriv ℝ (k + 1) g =
        (continuousMultilinearCurryRightEquiv' ℝ k (E d) F).symm ∘ iteratedFDeriv ℝ k (fderiv ℝ g) := by
      funext z; exact iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (n := k) (f := g) (x := z)
    rw [h1,
      ((continuousMultilinearCurryRightEquiv' ℝ k (E d) F).symm).norm_iteratedFDeriv_comp_left
        (iteratedFDeriv ℝ k (fderiv ℝ g)) x q,
      ih (fderiv ℝ g), norm_iteratedFDeriv_fderiv, Nat.add_right_comm]

/-- Derivative bounds for `η ↦ D^p_y [fderiv f (R (y - η)) e_a] v_p` where `f` is `C^∞` on `E d`. -/
lemma shift_grad_deriv_bounds {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {R : ℝ} (hR : 0 < R) (a : Fin (d + 1)) :
    let G : E d → E d → ℝ := fun y η => fderiv ℝ f (R • (y - η)) (EuclideanSpace.single a 1)
    (∀ η, ContDiff ℝ (⊤ : ℕ∞) (fun y => G y η)) ∧
    (∀ y, ContDiff ℝ (⊤ : ℕ∞) (fun η => G y η)) ∧
    Continuous (Function.uncurry G) ∧
    Continuous (fun p : E d × E d => fderiv ℝ (fun y => G y p.2) p.1) ∧
    Continuous (fun p : E d × E d => iteratedFDeriv ℝ 2 (fun y => G y p.2) p.1) ∧
    (∀ y η, |G y η| ≤ ‖iteratedFDeriv ℝ 1 f (R • (y - η))‖) ∧
    (∀ y η v, |fderiv ℝ (fun z => G z η) y v| ≤ R * ‖iteratedFDeriv ℝ 2 f (R • (y - η))‖ * ‖v‖) ∧
    (∀ y η v1 v2, |iteratedFDeriv ℝ 2 (fun z => G z η) y ![v1, v2]| ≤
      R ^ 2 * ‖iteratedFDeriv ℝ 3 f (R • (y - η))‖ * ‖v1‖ * ‖v2‖) ∧
    (∀ y η, ‖fderiv ℝ (fun z => G y z) η‖ ≤ R * ‖iteratedFDeriv ℝ 2 f (R • (y - η))‖) ∧
    (∀ y η, ‖iteratedFDeriv ℝ 2 (fun z => G y z) η‖ ≤ R ^ 2 * ‖iteratedFDeriv ℝ 3 f (R • (y - η))‖) ∧
    (∀ y η v, ‖fderiv ℝ (fun z => fderiv ℝ (fun w => G w z) y v) η‖ ≤
      R ^ 2 * ‖iteratedFDeriv ℝ 3 f (R • (y - η))‖ * ‖v‖) ∧
    (∀ y η v, ‖iteratedFDeriv ℝ 2 (fun z => fderiv ℝ (fun w => G w z) y v) η‖ ≤
      R ^ 3 * ‖iteratedFDeriv ℝ 4 f (R • (y - η))‖ * ‖v‖) ∧
    (∀ y η v1 v2, ‖fderiv ℝ (fun z => iteratedFDeriv ℝ 2 (fun w => G w z) y ![v1, v2]) η‖ ≤
      R ^ 3 * ‖iteratedFDeriv ℝ 4 f (R • (y - η))‖ * ‖v1‖ * ‖v2‖) ∧
    (∀ y η v1 v2, ‖iteratedFDeriv ℝ 2 (fun z => iteratedFDeriv ℝ 2 (fun w => G w z) y ![v1, v2]) η‖ ≤
      R ^ 4 * ‖iteratedFDeriv ℝ 5 f (R • (y - η))‖ * ‖v1‖ * ‖v2‖) := by
  intro G
  let ea : E d := EuclideanSpace.single a 1
  have hea : ‖ea‖ = 1 := by simp [ea]
  -- Define `φ₀(z) = fderiv ℝ f z ea`; notice `G y η = φ₀ (R • (y - η))`!
  let φ₀ : E d → ℝ := fun z => fderiv ℝ f z ea
  have hφ₀_cd : ContDiff ℝ (⊤ : ℕ∞) φ₀ :=
    (hf.fderiv_right (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ (⊤ : ℕ∞))).clm_apply contDiff_const
  -- Key identity: `‖iteratedFDeriv ℝ k φ₀ z‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f z‖`
  have hφ₀_norm : ∀ (k : ℕ) (z : E d), ‖iteratedFDeriv ℝ k φ₀ z‖ ≤ ‖iteratedFDeriv ℝ (k + 1) f z‖ := fun k z => by
    have hL : φ₀ = (ContinuousLinearMap.apply ℝ ℝ ea) ∘ (fderiv ℝ f) := rfl
    rw [hL, ContinuousLinearMap.iteratedFDeriv_comp_left _
      ((hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffAt.of_le (by simp)) le_rfl]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have hop : ‖ContinuousLinearMap.apply ℝ ℝ ea‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
      simpa [hea] using L.le_opNorm ea
    have hsucc : ‖iteratedFDeriv ℝ k (fderiv ℝ f) z‖ = ‖iteratedFDeriv ℝ (k + 1) f z‖ := by
      conv_rhs => rw [iteratedFDeriv_succ_eq_comp_right]
      simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [hsucc]; exact mul_le_of_le_one_left (norm_nonneg _) hop
  -- Scaling/translation derivatives of `z ↦ φ₀ (R • (y - η))`
  have hAff_y : ∀ η : E d, ContDiff ℝ (⊤ : ℕ∞) (fun y : E d => R • (y - η)) := fun η =>
    (contDiff_id.sub contDiff_const).const_smul R
  have hAff_η : ∀ y : E d, ContDiff ℝ (⊤ : ℕ∞) (fun η : E d => R • (y - η)) := fun y =>
    (contDiff_const.sub contDiff_id).const_smul R
  -- Exact formula for `iteratedFDeriv ℝ k (fun y => φ₀ (R • (y - η))) y m`
  have hiter_y : ∀ (k : ℕ) (y η : E d) (m : Fin k → E d),
      iteratedFDeriv ℝ k (fun z => G z η) y m =
        R ^ k * iteratedFDeriv ℝ k φ₀ (R • (y - η)) m := fun k y η m => by
    let L : E d →L[ℝ] E d := R • ContinuousLinearMap.id ℝ (E d)
    have heq : (fun z => G z η) = (fun w => φ₀ (w + (-(R • η)))) ∘ L := by
      funext z; simp [G, φ₀, L, ea, sub_eq_add_neg]
    have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun w : E d => φ₀ (w + (-(R • η)))) :=
      hφ₀_cd.comp (contDiff_id.add contDiff_const)
    rw [heq, L.iteratedFDeriv_comp_right hshift y (by simp),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_comp_add_right]
    have harg : L y + (-(R • η)) = R • (y - η) := by simp [L, sub_eq_add_neg]
    rw [harg]
    have hsm : (fun i : Fin k => L (m i)) = fun i : Fin k => R • m i := rfl
    rw [hsm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hiter_η : ∀ (k : ℕ) (y η : E d) (m : Fin k → E d),
      iteratedFDeriv ℝ k (fun z => G y z) η m =
        (-R) ^ k * iteratedFDeriv ℝ k φ₀ (R • (y - η)) m := fun k y η m => by
    let L : E d →L[ℝ] E d := (-R) • ContinuousLinearMap.id ℝ (E d)
    have heq : (fun z => G y z) = (fun w => φ₀ (w + R • y)) ∘ L := by
      funext z; simp [G, φ₀, L, ea, neg_smul, sub_eq_add_neg, add_comm]
    have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun w : E d => φ₀ (w + R • y)) :=
      hφ₀_cd.comp (contDiff_id.add contDiff_const)
    rw [heq, L.iteratedFDeriv_comp_right hshift η (by simp),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_comp_add_right]
    have harg : L η + R • y = R • (y - η) := by simp [L, neg_smul, sub_eq_add_neg, add_comm]
    rw [harg]
    have hsm : (fun i : Fin k => L (m i)) = fun i : Fin k => (-R) • m i := rfl
    rw [hsm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Same formula for `η ↦ iteratedFDeriv ℝ p (fun w => G w η) y mv`!
  have hiter_mixed : ∀ (p q : ℕ) (y η : E d) (mv : Fin p → E d) (mw : Fin q → E d),
      iteratedFDeriv ℝ q (fun z => iteratedFDeriv ℝ p (fun w => G w z) y mv) η mw =
        R ^ p * (-R) ^ q * iteratedFDeriv ℝ q (fun u => iteratedFDeriv ℝ p φ₀ u mv) (R • (y - η)) mw := by
    intro p q y η mv mw
    let ψ : E d → ℝ := fun u => iteratedFDeriv ℝ p φ₀ u mv
    have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => E d) ℝ mv).contDiff.comp
        (hφ₀_cd.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := p) (by simp))
    have hfn : (fun z => iteratedFDeriv ℝ p (fun w => G w z) y mv) =
        (R ^ p) • fun z => ψ (R • (y - z)) := by
      funext z; exact hiter_y p y z mv
    rw [hfn]
    have hsc := iteratedFDeriv_const_smul_apply (f := fun z => ψ (R • (y - z))) (a := R ^ p) (x := η) (i := q)
      ((hψ_cd.comp (hAff_η y)).contDiffAt.of_le (by simp))
    rw [hsc, smul_apply, smul_eq_mul]
    let L : E d →L[ℝ] E d := (-R) • ContinuousLinearMap.id ℝ (E d)
    have heq : (fun z => ψ (R • (y - z))) = (fun w => ψ (w + R • y)) ∘ L := by
      funext z; simp [L, neg_smul, sub_eq_add_neg, add_comm]
    have hshift : ContDiff ℝ (⊤ : ℕ∞) (fun w : E d => ψ (w + R • y)) :=
      hψ_cd.comp (contDiff_id.add contDiff_const)
    rw [heq, L.iteratedFDeriv_comp_right hshift η (by simp),
      ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_comp_add_right]
    have harg : L η + R • y = R • (y - η) := by simp [L, neg_smul, sub_eq_add_neg, add_comm]
    rw [harg]
    have hsm : (fun i : Fin q => L (mw i)) = fun i : Fin q => (-R) • mw i := rfl
    rw [hsm, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hψ_norm : ∀ (p q : ℕ) (u : E d) (mv : Fin p → E d),
      ‖iteratedFDeriv ℝ q (fun w => iteratedFDeriv ℝ p φ₀ w mv) u‖ ≤
        ‖iteratedFDeriv ℝ (p + q) φ₀ u‖ * ∏ i : Fin p, ‖mv i‖ := fun p q u mv => by
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin p => E d) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => E d) ℝ mv
    have hev_norm : ‖ev‖ ≤ ∏ i : Fin p, ‖mv i‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) fun T => by
        change ‖T mv‖ ≤ (∏ i : Fin p, ‖mv i‖) * ‖T‖
        rw [mul_comm]; exact ContinuousMultilinearMap.le_opNorm T mv
    have hcd_p : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ p φ₀) :=
      hφ₀_cd.iteratedFDeriv_right (m := (⊤ : ℕ∞)) (i := p) (by simp)
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left ev
      ((hcd_p.contDiffAt (x := u)).of_le (by simp)) (n := q) le_rfl
    change ‖iteratedFDeriv ℝ q (ev ∘ iteratedFDeriv ℝ p φ₀) u‖ ≤ _
    rw [hcomp]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have hqp : ‖iteratedFDeriv ℝ q (iteratedFDeriv ℝ p φ₀) u‖ = ‖iteratedFDeriv ℝ (p + q) φ₀ u‖ :=
      norm_iteratedFDeriv_iteratedFDeriv_eq p q φ₀ u
    rw [hqp]
    exact (mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hmixed_bd : ∀ (p q : ℕ) (y η : E d) (mv : Fin p → E d),
      ‖iteratedFDeriv ℝ q (fun z => iteratedFDeriv ℝ p (fun w => G w z) y mv) η‖ ≤
        R ^ (p + q) * ‖iteratedFDeriv ℝ (p + q + 1) f (R • (y - η))‖ * ∏ i : Fin p, ‖mv i‖ := fun p q y η mv => by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun mw => ?_
    rw [hiter_mixed p q y η mv mw, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow,
      abs_of_pos hR, abs_neg, abs_of_pos hR]
    have h1 : |iteratedFDeriv ℝ q (fun u => iteratedFDeriv ℝ p φ₀ u mv) (R • (y - η)) mw| ≤
        ‖iteratedFDeriv ℝ q (fun u => iteratedFDeriv ℝ p φ₀ u mv) (R • (y - η))‖ * ∏ j, ‖mw j‖ :=
      ContinuousMultilinearMap.le_opNorm _ mw
    have h2 := (hψ_norm p q (R • (y - η)) mv).trans
      (mul_le_mul_of_nonneg_right (hφ₀_norm (p + q) (R • (y - η))) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
    calc R ^ p * R ^ q * |iteratedFDeriv ℝ q (fun u => iteratedFDeriv ℝ p φ₀ u mv) (R • (y - η)) mw|
        ≤ R ^ p * R ^ q * ((‖iteratedFDeriv ℝ (p + q + 1) f (R • (y - η))‖ * ∏ i, ‖mv i‖) * ∏ j, ‖mw j‖) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
            (by positivity)
      _ = R ^ (p + q) * ‖iteratedFDeriv ℝ (p + q + 1) f (R • (y - η))‖ * (∏ i, ‖mv i‖) * ∏ j, ‖mw j‖ := by
          rw [pow_add]; ring
  have hsub_cont : Continuous (fun p : E d × E d => R • (p.1 - p.2)) :=
    (continuous_const (y := R)).smul (continuous_fst.sub continuous_snd)
  refine ⟨fun η => hφ₀_cd.comp (hAff_y η), fun y => hφ₀_cd.comp (hAff_η y),
    hφ₀_cd.continuous.comp hsub_cont, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun p : E d × E d => fderiv ℝ (fun y => G y p.2) p.1) =
        fun p => R • fderiv ℝ φ₀ (R • (p.1 - p.2)) := by
      funext p; ext v
      have h1 := hiter_y 1 p.1 p.2 ![v]
      simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, pow_one] at h1
      simpa only [smul_apply, smul_eq_mul] using h1
    rw [heq]; exact (continuous_const (y := R)).smul ((hφ₀_cd.continuous_fderiv (by simp)).comp hsub_cont)
  · have heq : (fun p : E d × E d => iteratedFDeriv ℝ 2 (fun y => G y p.2) p.1) =
        fun p => (R ^ 2) • iteratedFDeriv ℝ 2 φ₀ (R • (p.1 - p.2)) := by
      funext p; ext m; exact hiter_y 2 p.1 p.2 m
    rw [heq]; exact (continuous_const (y := R ^ 2)).smul
      (((hφ₀_cd.of_le (by simp)).continuous_iteratedFDeriv (n := 2) le_rfl).comp hsub_cont)
  · intro y η
    calc |G y η| = ‖φ₀ (R • (y - η))‖ := (Real.norm_eq_abs _).symm
      _ = ‖iteratedFDeriv ℝ 0 φ₀ (R • (y - η))‖ := (norm_iteratedFDeriv_zero (𝕜 := ℝ)).symm
      _ ≤ ‖iteratedFDeriv ℝ 1 f (R • (y - η))‖ := hφ₀_norm 0 _
  · intro y η v
    have h1 := hiter_y 1 y η ![v]
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero, pow_one] at h1
    rw [h1, abs_mul, abs_of_pos hR]
    calc R * |fderiv ℝ φ₀ (R • (y - η)) v|
        ≤ R * (‖fderiv ℝ φ₀ (R • (y - η))‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((fderiv ℝ φ₀ _).le_opNorm v) hR.le
      _ ≤ R * (‖iteratedFDeriv ℝ 2 f (R • (y - η))‖ * ‖v‖) := by
          rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hφ₀_norm 1 _) (norm_nonneg v)) hR.le
      _ = R * ‖iteratedFDeriv ℝ 2 f (R • (y - η))‖ * ‖v‖ := by ring
  · intro y η v1 v2
    rw [hiter_y 2 y η ![v1, v2], abs_mul, abs_of_pos (sq_pos_of_pos hR)]
    have h1 : |iteratedFDeriv ℝ 2 φ₀ (R • (y - η)) ![v1, v2]| ≤
        ‖iteratedFDeriv ℝ 2 φ₀ (R • (y - η))‖ * (‖v1‖ * ‖v2‖) := by
      simpa only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using
        ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 φ₀ (R • (y - η))) ![v1, v2]
    calc R ^ 2 * |iteratedFDeriv ℝ 2 φ₀ (R • (y - η)) ![v1, v2]|
        ≤ R ^ 2 * (‖iteratedFDeriv ℝ 3 f (R • (y - η))‖ * (‖v1‖ * ‖v2‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right (hφ₀_norm 2 _) (by positivity))) (sq_nonneg R)
      _ = R ^ 2 * ‖iteratedFDeriv ℝ 3 f (R • (y - η))‖ * ‖v1‖ * ‖v2‖ := by ring
  · intro y η
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have h := hmixed_bd 0 1 y η Fin.elim0
    simpa only [iteratedFDeriv_zero_apply, zero_add, pow_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h
  · intro y η
    have h := hmixed_bd 0 2 y η Fin.elim0
    simpa only [iteratedFDeriv_zero_apply, zero_add, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h
  · intro y η v
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have h := hmixed_bd 1 1 y η ![v]
    simpa only [iteratedFDeriv_one_apply, Fin.prod_univ_one, Matrix.cons_val_zero] using h
  · intro y η v
    have h := hmixed_bd 1 2 y η ![v]
    simpa only [iteratedFDeriv_one_apply, Fin.prod_univ_one, Matrix.cons_val_zero] using h
  · intro y η v1 v2
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have h := hmixed_bd 2 1 y η ![v1, v2]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_assoc] using h
  · intro y η v1 v2
    have h := hmixed_bd 2 2 y η ![v1, v2]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_assoc] using h

/-! ### Section 4: Single-Shell Bounds (Far Scale, Medium Scale `T ≤ t`, Near Scale `L ≤ t < T`) -/

/-- For an odd smooth kernel `g(η, ζ) = -g(ζ, η)`, `B_loc` with `χ ≡ 1` equals `2 * sphDisc (H * f)`. -/
lemma B_loc_one_odd_eq {d N : ℕ} (x : Fin N → Sphere d) (f : E d → ℝ) (g : E d → E d → ℝ)
    (hf_cont : Continuous f) (hg_cont : Continuous (Function.uncurry g))
    (hg_odd : ∀ y z : E d, g z y = -g y z) :
    B_loc d N x (fun _ => 1) f g =
      2 * sphDisc d N x (fun y => sphDisc d N x (g y) * f y) := by
  have hint_g1 : ∀ ζ : Sphere d, Integrable (fun η : Sphere d => g ζ.1 η.1) (σ d) := fun ζ =>
    continuous_integrable_sphere (hg_cont.comp (continuous_const.prodMk continuous_subtype_val))
  have hint_gf : ∀ ζ : Sphere d, Integrable (fun η : Sphere d => g ζ.1 η.1 * f η.1) (σ d) := fun ζ =>
    continuous_integrable_sphere
      ((hg_cont.comp (continuous_const.prodMk continuous_subtype_val)).mul (hf_cont.comp continuous_subtype_val))
  have hint_gf2 : ∀ η : Sphere d, Integrable (fun ζ : Sphere d => g ζ.1 η.1 * f ζ.1) (σ d) := fun η =>
    continuous_integrable_sphere
      ((hg_cont.comp (continuous_subtype_val.prodMk continuous_const)).mul (hf_cont.comp continuous_subtype_val))
  have hint_g2 : ∀ η : Sphere d, Integrable (fun ζ : Sphere d => g ζ.1 η.1) (σ d) := fun η =>
    continuous_integrable_sphere (hg_cont.comp (continuous_subtype_val.prodMk continuous_const))
  have hprod_1 : Integrable (fun p : Sphere d × Sphere d => g p.1.1 p.2.1 * f p.1.1) ((σ d).prod (σ d)) :=
    ((hg_cont.comp (continuous_subtype_val.prodMap continuous_subtype_val)).mul
      (hf_cont.comp (continuous_subtype_val.comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod_2 : Integrable (fun p : Sphere d × Sphere d => g p.1.1 p.2.1 * f p.2.1) ((σ d).prod (σ d)) :=
    ((hg_cont.comp (continuous_subtype_val.prodMap continuous_subtype_val)).mul
      (hf_cont.comp (continuous_subtype_val.comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hT1 : ∑ i : Fin N, ∑ j : Fin N, g (x i).1 (x j).1 * (f (x i).1 - f (x j).1) =
      2 * ∑ i : Fin N, (∑ j : Fin N, g (x i).1 (x j).1) * f (x i).1 := by
    have hsplit : ∑ i : Fin N, ∑ j : Fin N, g (x i).1 (x j).1 * (f (x i).1 - f (x j).1) =
        (∑ i : Fin N, ∑ j : Fin N, g (x i).1 (x j).1 * f (x i).1) -
        ∑ i : Fin N, ∑ j : Fin N, g (x i).1 (x j).1 * f (x j).1 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hswap : ∑ i : Fin N, ∑ j : Fin N, g (x i).1 (x j).1 * f (x j).1 =
        -(∑ i : Fin N, ∑ j : Fin N, g (x i).1 (x j).1 * f (x i).1) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by rw [hg_odd]; ring
    rw [hsplit, hswap]; simp_rw [← Finset.sum_mul]; ring
  have hT2 : ∑ i : Fin N, ∫ η : Sphere d, g (x i).1 η.1 * (f (x i).1 - f η.1) ∂(σ d) =
      (∑ i : Fin N, (∫ η : Sphere d, g (x i).1 η.1 ∂(σ d)) * f (x i).1) -
      ∫ η : Sphere d, (∑ i : Fin N, g (x i).1 η.1) * f η.1 ∂(σ d) := by
    have h1 : ∀ i : Fin N, ∫ η : Sphere d, g (x i).1 η.1 * (f (x i).1 - f η.1) ∂(σ d) =
        (∫ η : Sphere d, g (x i).1 η.1 ∂(σ d)) * f (x i).1 - ∫ η : Sphere d, g (x i).1 η.1 * f η.1 ∂(σ d) := fun i => by
      simp_rw [mul_sub]
      rw [integral_sub ((hint_g1 (x i)).mul_const _) (hint_gf (x i)), integral_mul_const]
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    rw [← integral_finsetSum _ fun i _ => hint_gf (x i)]
    refine integral_congr_ae (Eventually.of_forall fun η => by dsimp only; rw [Finset.sum_mul])
  have hT3 : ∑ j : Fin N, ∫ ζ : Sphere d, g ζ.1 (x j).1 * (f ζ.1 - f (x j).1) ∂(σ d) =
      (∫ ζ : Sphere d, (∑ j : Fin N, g ζ.1 (x j).1) * f ζ.1 ∂(σ d)) +
      ∑ j : Fin N, (∫ ζ : Sphere d, g (x j).1 ζ.1 ∂(σ d)) * f (x j).1 := by
    have h1 : ∀ j : Fin N, ∫ ζ : Sphere d, g ζ.1 (x j).1 * (f ζ.1 - f (x j).1) ∂(σ d) =
        (∫ ζ : Sphere d, g ζ.1 (x j).1 * f ζ.1 ∂(σ d)) +
          (∫ ζ : Sphere d, g (x j).1 ζ.1 ∂(σ d)) * f (x j).1 := fun j => by
      simp_rw [mul_sub]
      rw [integral_sub (hint_gf2 (x j)) ((hint_g2 (x j)).mul_const _), integral_mul_const]
      have hodd : ∫ ζ : Sphere d, g ζ.1 (x j).1 ∂(σ d) = -∫ ζ : Sphere d, g (x j).1 ζ.1 ∂(σ d) := by
        rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun ζ => hg_odd _ _)
      rw [hodd]; ring
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    rw [← integral_finsetSum _ fun j _ => hint_gf2 (x j)]
    refine integral_congr_ae (Eventually.of_forall fun ζ => by dsimp only; rw [Finset.sum_mul])
  have hT4 : ∫ ζ : Sphere d, ∫ η : Sphere d, g ζ.1 η.1 * (f ζ.1 - f η.1) ∂(σ d) ∂(σ d) =
      2 * ∫ ζ : Sphere d, (∫ η : Sphere d, g ζ.1 η.1 ∂(σ d)) * f ζ.1 ∂(σ d) := by
    have h1 : ∀ ζ : Sphere d, ∫ η : Sphere d, g ζ.1 η.1 * (f ζ.1 - f η.1) ∂(σ d) =
        (∫ η : Sphere d, g ζ.1 η.1 ∂(σ d)) * f ζ.1 - ∫ η : Sphere d, g ζ.1 η.1 * f η.1 ∂(σ d) := fun ζ => by
      simp_rw [mul_sub]
      rw [integral_sub ((hint_g1 ζ).mul_const _) (hint_gf ζ), integral_mul_const]
    simp_rw [h1]
    have hi1 : Integrable (fun ζ : Sphere d => (∫ η : Sphere d, g ζ.1 η.1 ∂(σ d)) * f ζ.1) (σ d) := by
      have := hprod_1.integral_prod_left
      exact this.congr (Eventually.of_forall fun ζ => by dsimp only; exact integral_mul_const _ _)
    rw [integral_sub hi1 hprod_2.integral_prod_left]
    have hswap : ∫ ζ : Sphere d, ∫ η : Sphere d, g ζ.1 η.1 * f η.1 ∂(σ d) ∂(σ d) =
        -∫ ζ : Sphere d, (∫ η : Sphere d, g ζ.1 η.1 ∂(σ d)) * f ζ.1 ∂(σ d) := by
      rw [integral_integral_swap hprod_2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      dsimp only; rw [← integral_mul_const, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ζ => by dsimp only; rw [hg_odd]; ring)
    rw [hswap]; ring
  have h2_odd : ∫ η : Sphere d, (∑ i : Fin N, g (x i).1 η.1) * f η.1 ∂(σ d) =
      -∫ ζ : Sphere d, (∑ j : Fin N, g ζ.1 (x j).1) * f ζ.1 ∂(σ d) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    dsimp only; rw [← neg_mul, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => hg_odd _ _
  -- Expand RHS `2 * sphDisc d N x (fun y => sphDisc d N x (g y) * f y)`
  have hRHS : sphDisc d N x (fun y => sphDisc d N x (g y) * f y) =
      (∑ i : Fin N, (∑ j : Fin N, g (x i).1 (x j).1) * f (x i).1) -
      (N : ℝ) * (∑ i : Fin N, (∫ η : Sphere d, g (x i).1 η.1 ∂(σ d)) * f (x i).1) -
      (N : ℝ) * (∫ ζ : Sphere d, (∑ j : Fin N, g ζ.1 (x j).1) * f ζ.1 ∂(σ d)) +
      (N : ℝ) ^ 2 * ∫ ζ : Sphere d, (∫ η : Sphere d, g ζ.1 η.1 ∂(σ d)) * f ζ.1 ∂(σ d) := by
    unfold sphDisc
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have hi1 : Integrable (fun ζ : Sphere d => (∑ j : Fin N, g ζ.1 (x j).1) * f ζ.1) (σ d) :=
      (integrable_finsetSum Finset.univ fun j _ => hint_gf2 (x j)).congr
        (Eventually.of_forall fun ζ => by dsimp only; rw [Finset.sum_mul])
    have hi2 : Integrable (fun ζ : Sphere d => (N : ℝ) * ((∫ η : Sphere d, g ζ.1 η.1 ∂(σ d)) * f ζ.1)) (σ d) :=
      (hprod_1.integral_prod_left.congr (Eventually.of_forall fun ζ => by dsimp only; exact integral_mul_const _ _)).const_mul _
    rw [integral_sub hi1 hi2, integral_const_mul]; ring
  unfold B_loc
  simp only [one_mul]
  rw [hT1, hT2, hT3, hT4, h2_odd, hRHS]; ring

/-- Splitting `B_loc` with arbitrary `χ` into `sphDisc (χ * H_1 * (f - c)) - sphDisc (H_2 * (f - c))`. -/
lemma B_loc_split_center {d N : ℕ} (x : Fin N → Sphere d) (χ f : E d → ℝ) (g : E d → E d → ℝ)
    (c : ℝ) (hχ_cont : Continuous χ) (hf_cont : Continuous f) (hg_cont : Continuous (Function.uncurry g)) :
    B_loc d N x χ f g =
      sphDisc d N x (fun y => χ y * sphDisc d N x (g y) * (f y - c)) -
      sphDisc d N x (fun z => sphDisc d N x (fun y => χ y * g y z) * (f z - c)) := by
  let f' : E d → ℝ := fun y => f y - c
  have hf'_cont : Continuous f' := hf_cont.sub continuous_const
  have hsub : ∀ y z : E d, f y - f z = f' y - f' z := fun y z => by dsimp [f']; ring
  have hint_η1 : ∀ ζ : Sphere d, Integrable (fun η : Sphere d => χ ζ.1 * g ζ.1 η.1 * f' ζ.1) (σ d) := fun ζ =>
    continuous_integrable_sphere
      ((continuous_const.mul (hg_cont.comp (continuous_const.prodMk continuous_subtype_val))).mul continuous_const)
  have hint_η2 : ∀ ζ : Sphere d, Integrable (fun η : Sphere d => χ ζ.1 * g ζ.1 η.1 * f' η.1) (σ d) := fun ζ =>
    continuous_integrable_sphere
      ((continuous_const.mul (hg_cont.comp (continuous_const.prodMk continuous_subtype_val))).mul
        (hf'_cont.comp continuous_subtype_val))
  have hint_ζ1 : ∀ η : Sphere d, Integrable (fun ζ : Sphere d => χ ζ.1 * g ζ.1 η.1 * f' ζ.1) (σ d) := fun η =>
    continuous_integrable_sphere
      (((hχ_cont.comp continuous_subtype_val).mul (hg_cont.comp (continuous_subtype_val.prodMk continuous_const))).mul
        (hf'_cont.comp continuous_subtype_val))
  have hint_ζ2 : ∀ η : Sphere d, Integrable (fun ζ : Sphere d => χ ζ.1 * g ζ.1 η.1 * f' η.1) (σ d) := fun η =>
    continuous_integrable_sphere
      (((hχ_cont.comp continuous_subtype_val).mul (hg_cont.comp (continuous_subtype_val.prodMk continuous_const))).mul
        continuous_const)
  have hprod1 : Integrable (fun p : Sphere d × Sphere d => χ p.1.1 * g p.1.1 p.2.1 * f' p.1.1) ((σ d).prod (σ d)) :=
    (((hχ_cont.comp (continuous_subtype_val.comp continuous_fst)).mul
      (hg_cont.comp (continuous_subtype_val.prodMap continuous_subtype_val))).mul
      (hf'_cont.comp (continuous_subtype_val.comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprod2 : Integrable (fun p : Sphere d × Sphere d => χ p.1.1 * g p.1.1 p.2.1 * f' p.2.1) ((σ d).prod (σ d)) :=
    (((hχ_cont.comp (continuous_subtype_val.comp continuous_fst)).mul
      (hg_cont.comp (continuous_subtype_val.prodMap continuous_subtype_val))).mul
      (hf'_cont.comp (continuous_subtype_val.comp continuous_snd))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- Rewrite `B_loc` using `f' ζ - f' η` and split into `f' ζ` part minus `f' η` part
  have hT1 : ∑ i : Fin N, ∑ j : Fin N, χ (x i).1 * g (x i).1 (x j).1 * (f' (x i).1 - f' (x j).1) =
      (∑ i : Fin N, χ (x i).1 * (∑ j : Fin N, g (x i).1 (x j).1) * f' (x i).1) -
      ∑ j : Fin N, (∑ i : Fin N, χ (x i).1 * g (x i).1 (x j).1) * f' (x j).1 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.sum_mul]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  have hT2 : ∑ i : Fin N, ∫ η : Sphere d, χ (x i).1 * g (x i).1 η.1 * (f' (x i).1 - f' η.1) ∂(σ d) =
      (∑ i : Fin N, χ (x i).1 * (∫ η : Sphere d, g (x i).1 η.1 ∂(σ d)) * f' (x i).1) -
      ∫ η : Sphere d, (∑ i : Fin N, χ (x i).1 * g (x i).1 η.1) * f' η.1 ∂(σ d) := by
    have h1 : ∀ i : Fin N, ∫ η : Sphere d, χ (x i).1 * g (x i).1 η.1 * (f' (x i).1 - f' η.1) ∂(σ d) =
        χ (x i).1 * (∫ η : Sphere d, g (x i).1 η.1 ∂(σ d)) * f' (x i).1 -
          ∫ η : Sphere d, χ (x i).1 * g (x i).1 η.1 * f' η.1 ∂(σ d) := fun i => by
      simp_rw [mul_sub]
      rw [integral_sub (hint_η1 (x i)) (hint_η2 (x i)), integral_mul_const, integral_const_mul]
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    rw [← integral_finsetSum _ fun i _ => hint_η2 (x i)]
    refine integral_congr_ae (Eventually.of_forall fun η => by dsimp only; rw [Finset.sum_mul])
  have hT3 : ∑ j : Fin N, ∫ ζ : Sphere d, χ ζ.1 * g ζ.1 (x j).1 * (f' ζ.1 - f' (x j).1) ∂(σ d) =
      (∫ ζ : Sphere d, χ ζ.1 * (∑ j : Fin N, g ζ.1 (x j).1) * f' ζ.1 ∂(σ d)) -
      ∑ j : Fin N, (∫ ζ : Sphere d, χ ζ.1 * g ζ.1 (x j).1 ∂(σ d)) * f' (x j).1 := by
    have h1 : ∀ j : Fin N, ∫ ζ : Sphere d, χ ζ.1 * g ζ.1 (x j).1 * (f' ζ.1 - f' (x j).1) ∂(σ d) =
        (∫ ζ : Sphere d, χ ζ.1 * g ζ.1 (x j).1 * f' ζ.1 ∂(σ d)) -
          (∫ ζ : Sphere d, χ ζ.1 * g ζ.1 (x j).1 ∂(σ d)) * f' (x j).1 := fun j => by
      simp_rw [mul_sub]
      rw [integral_sub (hint_ζ1 (x j)) (hint_ζ2 (x j)), integral_mul_const]
    simp_rw [h1, Finset.sum_sub_distrib]
    congr 1
    rw [← integral_finsetSum _ fun j _ => hint_ζ1 (x j)]
    refine integral_congr_ae (Eventually.of_forall fun ζ => by dsimp only; rw [Finset.mul_sum, Finset.sum_mul])
  have hT4 : ∫ ζ : Sphere d, ∫ η : Sphere d, χ ζ.1 * g ζ.1 η.1 * (f' ζ.1 - f' η.1) ∂(σ d) ∂(σ d) =
      (∫ ζ : Sphere d, χ ζ.1 * (∫ η : Sphere d, g ζ.1 η.1 ∂(σ d)) * f' ζ.1 ∂(σ d)) -
      ∫ η : Sphere d, (∫ ζ : Sphere d, χ ζ.1 * g ζ.1 η.1 ∂(σ d)) * f' η.1 ∂(σ d) := by
    have h1 : ∀ ζ : Sphere d, ∫ η : Sphere d, χ ζ.1 * g ζ.1 η.1 * (f' ζ.1 - f' η.1) ∂(σ d) =
        (∫ η : Sphere d, χ ζ.1 * g ζ.1 η.1 * f' ζ.1 ∂(σ d)) -
          ∫ η : Sphere d, χ ζ.1 * g ζ.1 η.1 * f' η.1 ∂(σ d) := fun ζ => by
      simp_rw [mul_sub]; exact integral_sub (hint_η1 ζ) (hint_η2 ζ)
    simp_rw [h1]
    rw [integral_sub hprod1.integral_prod_left hprod2.integral_prod_left]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun ζ => by dsimp only; rw [integral_mul_const, integral_const_mul])
    · rw [integral_integral_swap hprod2]
      refine integral_congr_ae (Eventually.of_forall fun η => by dsimp only; rw [integral_mul_const])
  -- Expand both terms on RHS
  have hR1 : sphDisc d N x (fun y => χ y * sphDisc d N x (g y) * f' y) =
      (∑ i : Fin N, χ (x i).1 * (∑ j : Fin N, g (x i).1 (x j).1) * f' (x i).1) -
      (N : ℝ) * (∑ i : Fin N, χ (x i).1 * (∫ η : Sphere d, g (x i).1 η.1 ∂(σ d)) * f' (x i).1) -
      (N : ℝ) * (∫ ζ : Sphere d, χ ζ.1 * (∑ j : Fin N, g ζ.1 (x j).1) * f' ζ.1 ∂(σ d)) +
      (N : ℝ) ^ 2 * ∫ ζ : Sphere d, χ ζ.1 * (∫ η : Sphere d, g ζ.1 η.1 ∂(σ d)) * f' ζ.1 ∂(σ d) := by
    unfold sphDisc
    have heq : ∀ y : E d, χ y * ((∑ j : Fin N, g y (x j).1) - (N : ℝ) * ∫ η : Sphere d, g y η.1 ∂(σ d)) * f' y =
        χ y * (∑ j : Fin N, g y (x j).1) * f' y - (N : ℝ) * (χ y * (∫ η : Sphere d, g y η.1 ∂(σ d)) * f' y) :=
      fun _ => by ring
    simp_rw [heq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hi1 : Integrable (fun ζ : Sphere d => χ ζ.1 * (∑ j : Fin N, g ζ.1 (x j).1) * f' ζ.1) (σ d) :=
      (integrable_finsetSum Finset.univ fun j _ => hint_ζ1 (x j)).congr
        (Eventually.of_forall fun ζ => by dsimp only; rw [Finset.mul_sum, Finset.sum_mul])
    have hi2 : Integrable (fun ζ : Sphere d => (N : ℝ) * (χ ζ.1 * (∫ η : Sphere d, g ζ.1 η.1 ∂(σ d)) * f' ζ.1)) (σ d) :=
      (hprod1.integral_prod_left.congr
        (Eventually.of_forall fun ζ => by dsimp only; rw [integral_mul_const, integral_const_mul])).const_mul _
    rw [integral_sub hi1 hi2, integral_const_mul]; ring
  have hR2 : sphDisc d N x (fun z => sphDisc d N x (fun y => χ y * g y z) * f' z) =
      (∑ j : Fin N, (∑ i : Fin N, χ (x i).1 * g (x i).1 (x j).1) * f' (x j).1) -
      (N : ℝ) * (∑ j : Fin N, (∫ ζ : Sphere d, χ ζ.1 * g ζ.1 (x j).1 ∂(σ d)) * f' (x j).1) -
      (N : ℝ) * (∫ η : Sphere d, (∑ i : Fin N, χ (x i).1 * g (x i).1 η.1) * f' η.1 ∂(σ d)) +
      (N : ℝ) ^ 2 * ∫ η : Sphere d, (∫ ζ : Sphere d, χ ζ.1 * g ζ.1 η.1 ∂(σ d)) * f' η.1 ∂(σ d) := by
    unfold sphDisc
    have heq : ∀ z : E d, ((∑ i : Fin N, χ (x i).1 * g (x i).1 z) - (N : ℝ) * ∫ ζ : Sphere d, χ ζ.1 * g ζ.1 z ∂(σ d)) * f' z =
        (∑ i : Fin N, χ (x i).1 * g (x i).1 z) * f' z - (N : ℝ) * ((∫ ζ : Sphere d, χ ζ.1 * g ζ.1 z ∂(σ d)) * f' z) :=
      fun _ => by ring
    simp_rw [heq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hi1 : Integrable (fun η : Sphere d => (∑ i : Fin N, χ (x i).1 * g (x i).1 η.1) * f' η.1) (σ d) :=
      (integrable_finsetSum Finset.univ fun i _ => hint_η2 (x i)).congr
        (Eventually.of_forall fun η => by dsimp only; rw [Finset.sum_mul])
    have hi2 : Integrable (fun η : Sphere d => (N : ℝ) * ((∫ ζ : Sphere d, χ ζ.1 * g ζ.1 η.1 ∂(σ d)) * f' η.1)) (σ d) :=
      (hprod2.integral_prod_right.congr
        (Eventually.of_forall fun η => by dsimp only; rw [integral_mul_const])).const_mul _
    rw [integral_sub hi1 hi2, integral_const_mul]; ring
  unfold B_loc
  simp_rw [hsub]
  rw [hT1, hT2, hT3, hT4, hR1, hR2]; ring

/-- Gradient of an even smooth function is odd. -/
lemma fderiv_even_odd {d : ℕ} {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (heven : ∀ z : E d, f (-z) = f z) (z v : E d) :
    fderiv ℝ f (-z) v = -(fderiv ℝ f z v) := by
  have hcomp := ((hf.differentiable (by simp) (-z)).hasFDerivAt.comp z (hasFDerivAt_id z).neg).fderiv
  have hfun : (f ∘ Neg.neg) = f := funext heven
  rw [hfun] at hcomp
  have h1 := congrArg (fun L : E d →L[ℝ] ℝ => L v) hcomp
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg] at h1
  linarith

/-- Coordinatewise decomposition `B_sph_smooth (fderiv f) = ∑ a, B_loc 1 v_a g_a`. -/
lemma B_sph_smooth_coord_decomp {d N : ℕ} (_hd : 2 ≤ d) (x : Fin N → Sphere d)
    {f : E d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {v : Sphere d → E d} {vExt : E d → E d} (hvExt_cont : Continuous vExt)
    (hvExt_eq : ∀ ζ : Sphere d, vExt ζ.1 = v ζ) :
    let R : ℝ := R_scale d N
    B_sph_smooth d N x v (fderiv ℝ f) =
      ∑ a : Fin (d + 1), B_loc d N x (fun _ => 1) (fun y => (vExt y).ofLp a)
        (fun y η => fderiv ℝ f (R • (y - η)) (EuclideanSpace.single a 1)) := by
  intro R
  let g_a : Fin (d + 1) → E d → E d → ℝ := fun a y η =>
    fderiv ℝ f (R • (y - η)) (EuclideanSpace.single a 1)
  let v_a : Fin (d + 1) → E d → ℝ := fun a y => (vExt y).ofLp a
  have hbasis : ∀ u : E d, u = ∑ a : Fin (d + 1), u.ofLp a • EuclideanSpace.single a (1 : ℝ) := fun u => by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hK_sum : ∀ ζ η : Sphere d,
      fderiv ℝ f (R • (ζ.1 - η.1)) (v ζ - v η) =
      ∑ a : Fin (d + 1), 1 * g_a a ζ.1 η.1 * (v_a a ζ.1 - v_a a η.1) := fun ζ η => by
    rw [← hvExt_eq ζ, ← hvExt_eq η]
    have hvec : vExt ζ.1 - vExt η.1 =
        ∑ a : Fin (d + 1), (v_a a ζ.1 - v_a a η.1) • EuclideanSpace.single a (1 : ℝ) := by
      simpa only [v_a, WithLp.ofLp_sub, Pi.sub_apply] using hbasis (vExt ζ.1 - vExt η.1)
    conv_lhs => rw [hvec]
    rw [map_sum]; refine Finset.sum_congr rfl fun a _ => by
      rw [map_smul, smul_eq_mul]; dsimp [g_a]; ring
  have hga_cont : ∀ a, Continuous (Function.uncurry (g_a a)) := fun a =>
    ((hf.continuous_fderiv (by simp)).comp
      ((continuous_const (y := R)).smul (continuous_fst.sub continuous_snd))).clm_apply continuous_const
  have hva_cont : ∀ a, Continuous (v_a a) := fun a =>
    (PiLp.continuous_apply 2 _ a).comp hvExt_cont
  unfold B_sph_smooth B_loc
  dsimp only [R] at hK_sum
  simp_rw [hK_sum]
  have hs1 : ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin (d + 1), 1 * g_a a (x i).1 (x j).1 * (v_a a (x i).1 - v_a a (x j).1) =
      ∑ a : Fin (d + 1), ∑ i : Fin N, ∑ j : Fin N, 1 * g_a a (x i).1 (x j).1 * (v_a a (x i).1 - v_a a (x j).1) := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hs2 : ∑ i : Fin N, ∫ η : Sphere d, ∑ a : Fin (d + 1), 1 * g_a a (x i).1 η.1 * (v_a a (x i).1 - v_a a η.1) ∂(σ d) =
      ∑ a : Fin (d + 1), ∑ i : Fin N, ∫ η : Sphere d, 1 * g_a a (x i).1 η.1 * (v_a a (x i).1 - v_a a η.1) ∂(σ d) := by
    have h : ∀ i : Fin N, ∫ η : Sphere d, ∑ a : Fin (d + 1), 1 * g_a a (x i).1 η.1 * (v_a a (x i).1 - v_a a η.1) ∂(σ d) =
        ∑ a : Fin (d + 1), ∫ η : Sphere d, 1 * g_a a (x i).1 η.1 * (v_a a (x i).1 - v_a a η.1) ∂(σ d) := fun i =>
      integral_finsetSum _ fun a _ => continuous_integrable_sphere
        ((continuous_const.mul ((hga_cont a).comp (continuous_const.prodMk continuous_subtype_val))).mul
          (continuous_const.sub ((hva_cont a).comp continuous_subtype_val)))
    simp_rw [h]; rw [Finset.sum_comm]
  have hs3 : ∑ j : Fin N, ∫ ζ : Sphere d, ∑ a : Fin (d + 1), 1 * g_a a ζ.1 (x j).1 * (v_a a ζ.1 - v_a a (x j).1) ∂(σ d) =
      ∑ a : Fin (d + 1), ∑ j : Fin N, ∫ ζ : Sphere d, 1 * g_a a ζ.1 (x j).1 * (v_a a ζ.1 - v_a a (x j).1) ∂(σ d) := by
    have h : ∀ j : Fin N, ∫ ζ : Sphere d, ∑ a : Fin (d + 1), 1 * g_a a ζ.1 (x j).1 * (v_a a ζ.1 - v_a a (x j).1) ∂(σ d) =
        ∑ a : Fin (d + 1), ∫ ζ : Sphere d, 1 * g_a a ζ.1 (x j).1 * (v_a a ζ.1 - v_a a (x j).1) ∂(σ d) := fun j =>
      integral_finsetSum _ fun a _ => continuous_integrable_sphere
        ((continuous_const.mul ((hga_cont a).comp (continuous_subtype_val.prodMk continuous_const))).mul
          (((hva_cont a).comp continuous_subtype_val).sub continuous_const))
    simp_rw [h]; rw [Finset.sum_comm]
  have hs4 : ∫ ζ : Sphere d, ∫ η : Sphere d, ∑ a : Fin (d + 1), 1 * g_a a ζ.1 η.1 * (v_a a ζ.1 - v_a a η.1) ∂(σ d) ∂(σ d) =
      ∑ a : Fin (d + 1), ∫ ζ : Sphere d, ∫ η : Sphere d, 1 * g_a a ζ.1 η.1 * (v_a a ζ.1 - v_a a η.1) ∂(σ d) ∂(σ d) := by
    have h : ∀ ζ : Sphere d, ∫ η : Sphere d, ∑ a : Fin (d + 1), 1 * g_a a ζ.1 η.1 * (v_a a ζ.1 - v_a a η.1) ∂(σ d) =
        ∑ a : Fin (d + 1), ∫ η : Sphere d, 1 * g_a a ζ.1 η.1 * (v_a a ζ.1 - v_a a η.1) ∂(σ d) := fun ζ =>
      integral_finsetSum _ fun a _ => continuous_integrable_sphere
        ((continuous_const.mul ((hga_cont a).comp (continuous_const.prodMk continuous_subtype_val))).mul
          (continuous_const.sub ((hva_cont a).comp continuous_subtype_val)))
    simp_rw [h]
    refine integral_finsetSum _ fun a _ => ?_
    have hprod : Integrable (fun p : Sphere d × Sphere d =>
        1 * g_a a p.1.1 p.2.1 * (v_a a p.1.1 - v_a a p.2.1)) ((σ d).prod (σ d)) :=
      ((continuous_const.mul ((hga_cont a).comp (continuous_subtype_val.prodMap continuous_subtype_val))).mul
        (((hva_cont a).comp (continuous_subtype_val.comp continuous_fst)).sub
          ((hva_cont a).comp (continuous_subtype_val.comp continuous_snd)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact hprod.integral_prod_left
  rw [hs1, hs2, hs3, hs4, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rfl

/-- Radial projection onto `S^d` (`y ↦ ‖y‖⁻¹ • y`). -/
def radProj {d : ℕ} (y : E d) : E d := ‖y‖⁻¹ • y

lemma radProj_norm_eq_one {d : ℕ} {y : E d} (hy : y ≠ 0) : ‖radProj y‖ = 1 := by
  dsimp [radProj]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hy)),
    inv_mul_cancel₀ (norm_pos_iff.mpr hy).ne']

lemma radProj_sphere {d : ℕ} (ζ : Sphere d) : radProj ζ.1 = ζ.1 := by
  dsimp [radProj]; rw [norm_sphere_val ζ, inv_one, one_smul]

/-- `C^2` regularity and explicit derivative bounds of `radProj` on `{y : E d | 1 / 2 < ‖y‖}`. -/
lemma radProj_contDiffAt_bounds {d : ℕ} {y : E d} (hy : 1 / 2 < ‖y‖) :
    ContDiffAt ℝ (⊤ : ℕ∞) (radProj (d := d)) y ∧
    ‖fderiv ℝ (radProj (d := d)) y‖ ≤ 4 ∧
    ‖iteratedFDeriv ℝ 2 (radProj (d := d)) y‖ ≤ 32 := by
  have hy_pos : 0 < ‖y‖ := by linarith
  have hsq_pos : 0 < inner ℝ y y := by rw [real_inner_self_eq_norm_sq]; positivity
  let s : E d → ℝ := fun z => inner ℝ z z
  let q : E d → ℝ := fun z => (s z) ^ (-(1 / 2 : ℝ))
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) s := contDiff_id.inner ℝ contDiff_id
  have hq_cd : ∀ z : E d, 1 / 2 < ‖z‖ → ContDiffAt ℝ (⊤ : ℕ∞) q z := fun z hz => by
    have hz_sq : 0 < s z := by dsimp [s]; rw [real_inner_self_eq_norm_sq]; positivity
    exact hs_cd.contDiffAt.rpow_const_of_ne hz_sq.ne'
  have hq_eq : ∀ z : E d, 1 / 2 < ‖z‖ → q z = ‖z‖⁻¹ := fun z hz => by
    dsimp [q, s]; rw [real_inner_self_eq_norm_sq]
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
    norm_num; exact Real.rpow_neg_one ‖z‖
  have hrad_ev : radProj (d := d) =ᶠ[𝓝 y] fun z => q z • z := by
    refine Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) continuous_norm).mem_nhds hy) fun z hz => ?_
    dsimp [radProj]; rw [hq_eq z hz]
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (radProj (d := d)) y :=
    ((hq_cd y hy).smul contDiffAt_id).congr_of_eventuallyEq hrad_ev
  have hs_fd_all : ∀ z : E d, HasFDerivAt s ((2 : ℝ) • innerSL ℝ z) z := fun z => by
    refine ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_fderiv ?_
    ext w
    have hcomm : inner ℝ w z = inner ℝ z w := real_inner_comm z w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      fderivInnerCLM_apply, smul_apply, smul_eq_mul]
    change inner ℝ z w + inner ℝ w z = 2 * inner ℝ z w
    linarith
  have hq_fd : ∀ z : E d, 1 / 2 < ‖z‖ →
      HasFDerivAt q ((-(‖z‖ ^ (-3 : ℝ))) • innerSL ℝ z) z := fun z hz => by
    have hz_pos : 0 < ‖z‖ := by linarith
    have hz_sq : 0 < s z := by dsimp [s]; rw [real_inner_self_eq_norm_sq]; positivity
    have hrp := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hz_sq.ne')).comp_hasFDerivAt z
      (f := s) (hs_fd_all z)
    have hcoeff : -(1 / 2 : ℝ) * (s z) ^ (-(1 / 2 : ℝ) - 1) * 2 = -(‖z‖ ^ (-3 : ℝ)) := by
      dsimp [s]; rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz_pos.le, Nat.cast_ofNat]
      have hexp : (2 : ℝ) * (-(1 / 2 : ℝ) - 1) = -3 := by norm_num
      rw [hexp]; ring
    refine hrp.congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]
    rw [← hcoeff]; ring
  have hq_d1_norm : ‖fderiv ℝ q y‖ ≤ ‖y‖ ^ (-2 : ℝ) := by
    rw [(hq_fd y hy).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hy_pos.le _) fun v => ?_
    change |(-(‖y‖ ^ (-3 : ℝ))) * inner ℝ y v| ≤ _
    rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hy_pos (-3 : ℝ))]
    calc ‖y‖ ^ (-3 : ℝ) * |inner ℝ y v|
        ≤ ‖y‖ ^ (-3 : ℝ) * (‖y‖ * ‖v‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y v) (Real.rpow_nonneg hy_pos.le _)
      _ = (‖y‖ ^ (-3 : ℝ) * ‖y‖ ^ (1 : ℝ)) * ‖v‖ := by rw [Real.rpow_one]; ring
      _ = ‖y‖ ^ (-2 : ℝ) * ‖v‖ := by rw [← Real.rpow_add hy_pos]; norm_num
  have hq_d2_norm : ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ 4 * ‖y‖ ^ (-3 : ℝ) := by
    have hfd_ev : fderiv ℝ q =ᶠ[𝓝 y] fun z => (-(s z ^ (-(3 / 2 : ℝ)))) • innerSL ℝ z := by
      refine Filter.eventually_of_mem ((isOpen_lt (continuous_const (y := (1 / 2 : ℝ))) continuous_norm).mem_nhds hy) fun z hz => ?_
      rw [(hq_fd z hz).fderiv]
      congr 1; dsimp [s]; rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
      norm_num
    have hsc_fd : HasFDerivAt (fun z => -(s z ^ (-(3 / 2 : ℝ))))
        (((3 : ℝ) * ‖y‖ ^ (-5 : ℝ)) • innerSL ℝ y) y := by
      have h1 := ((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hsq_pos.ne')).comp_hasFDerivAt y
        (f := s) (hs_fd_all y)).neg
      refine h1.congr_fderiv ?_
      ext v; simp only [neg_apply, smul_apply, smul_eq_mul]
      have hc : -(-(3 / 2 : ℝ) * (s y) ^ (-(3 / 2 : ℝ) - 1) * 2) = 3 * ‖y‖ ^ (-5 : ℝ) := by
        dsimp [s]; rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy_pos.le, Nat.cast_ofNat]
        have hexp : (2 : ℝ) * (-(3 / 2 : ℝ) - 1) = -5 := by norm_num
        rw [hexp]; ring
      rw [← hc]; ring
    have hsm := hsc_fd.smul (innerSL ℝ : E d →L[ℝ] (E d →L[ℝ] ℝ)).hasFDerivAt
    rw [hfd_ev.fderiv_eq]
    change ‖fderiv ℝ ((fun z => -(s z ^ (-(3 / 2 : ℝ)))) • (innerSL ℝ : E d → E d →L[ℝ] ℝ)) y‖ ≤ _
    rw [hsm.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    change |(-(s y ^ (-(3 / 2 : ℝ)))) * inner ℝ v w + (3 * ‖y‖ ^ (-5 : ℝ) * inner ℝ y v) * inner ℝ y w| ≤ _
    have hsy : s y ^ (-(3 / 2 : ℝ)) = ‖y‖ ^ (-3 : ℝ) := by
      dsimp [s]; rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy_pos.le]; norm_num
    rw [hsy]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(-(‖y‖ ^ (-3 : ℝ))) * inner ℝ v w| ≤ ‖y‖ ^ (-3 : ℝ) * (‖v‖ * ‖w‖) := by
      rw [abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hy_pos (-3 : ℝ))]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) (Real.rpow_nonneg hy_pos.le _)
    have h2 : |(3 * ‖y‖ ^ (-5 : ℝ) * inner ℝ y v) * inner ℝ y w| ≤ 3 * ‖y‖ ^ (-3 : ℝ) * (‖v‖ * ‖w‖) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (Real.rpow_pos_of_pos hy_pos (-5 : ℝ))]
      have hvw : |inner ℝ y v| * |inner ℝ y w| ≤ (‖y‖ * ‖v‖) * (‖y‖ * ‖w‖) :=
        mul_le_mul (abs_real_inner_le_norm y v) (abs_real_inner_le_norm y w) (abs_nonneg _) (by positivity)
      have hpow : ‖y‖ ^ (-5 : ℝ) * (‖y‖ * ‖y‖) = ‖y‖ ^ (-3 : ℝ) := by
        rw [← sq, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hy_pos]; norm_num
      calc 3 * ‖y‖ ^ (-5 : ℝ) * |inner ℝ y v| * |inner ℝ y w|
          = 3 * ‖y‖ ^ (-5 : ℝ) * (|inner ℝ y v| * |inner ℝ y w|) := by ring
        _ ≤ 3 * ‖y‖ ^ (-5 : ℝ) * ((‖y‖ * ‖v‖) * (‖y‖ * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hvw (by positivity)
        _ = 3 * (‖y‖ ^ (-5 : ℝ) * (‖y‖ * ‖y‖)) * (‖v‖ * ‖w‖) := by ring
        _ = 3 * ‖y‖ ^ (-3 : ℝ) * (‖v‖ * ‖w‖) := by rw [hpow]
    linarith
  let U_open : Set (E d) := {z : E d | 1 / 2 < ‖z‖}
  have hU_open : IsOpen U_open := isOpen_lt continuous_const continuous_norm
  have hq_on : ContDiffOn ℝ 2 q U_open := fun z hz => ((hq_cd z hz).of_le (by simp)).contDiffWithinAt
  have hsmul : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (radProj (d := d)) y‖ ≤
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i q y‖ * ‖iteratedFDeriv ℝ (k - i) (id : E d → E d) y‖ := by
    intro k hk
    rw [(EventuallyEq.iteratedFDeriv ℝ hrad_ev k).eq_of_nhds]
    have h := norm_iteratedFDerivWithin_smul_le hq_on (contDiffOn_id (s := U_open))
      hU_open.uniqueDiffOn hy (n := k) (by exact_mod_cast hk)
    simpa only [iteratedFDerivWithin_of_isOpen _ hU_open hy, id_eq] using h
  have hid1 : ‖fderiv ℝ (id : E d → E d) y‖ ≤ 1 := by
    rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le
  have hid2 : ‖iteratedFDeriv ℝ 2 (id : E d → E d) y‖ = 0 := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have h1 : fderiv ℝ (id : E d → E d) = fun _ => ContinuousLinearMap.id ℝ (E d) := funext fun _ => fderiv_id
    rw [h1, fderiv_const_apply, norm_zero]
  have hy_inv_le : ‖y‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ hy_pos (by norm_num)]; linarith
  have hy_m2_le : ‖y‖ ^ (-2 : ℝ) ≤ 4 := by
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hy_pos.le, Real.rpow_natCast, ← inv_pow]
    nlinarith [inv_pos.mpr hy_pos]
  have hy_m2_mul : ‖y‖ ^ (-2 : ℝ) * ‖y‖ = ‖y‖⁻¹ := by
    calc ‖y‖ ^ (-2 : ℝ) * ‖y‖ = ‖y‖ ^ (-2 : ℝ) * ‖y‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖y‖ ^ ((-2 : ℝ) + 1) := (Real.rpow_add hy_pos _ _).symm
      _ = ‖y‖⁻¹ := by norm_num; exact Real.rpow_neg_one ‖y‖
  have hy_m3_mul : ‖y‖ ^ (-3 : ℝ) * ‖y‖ = ‖y‖ ^ (-2 : ℝ) := by
    calc ‖y‖ ^ (-3 : ℝ) * ‖y‖ = ‖y‖ ^ (-3 : ℝ) * ‖y‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖y‖ ^ ((-3 : ℝ) + 1) := (Real.rpow_add hy_pos _ _).symm
      _ = ‖y‖ ^ (-2 : ℝ) := by norm_num
  refine ⟨hcd, ?_, ?_⟩
  · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    refine (hsmul 1 (by omega)).trans ?_
    have hsum1 : (∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i q y‖ *
        ‖iteratedFDeriv ℝ (1 - i) (id : E d → E d) y‖) =
        |q y| * ‖fderiv ℝ (id : E d → E d) y‖ + ‖fderiv ℝ q y‖ * ‖y‖ := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self,
        Nat.sub_zero, Nat.sub_self, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
        norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
      simp only [Nat.cast_one, one_mul, Real.norm_eq_abs, id_eq]
    rw [hsum1, hq_eq y hy, abs_of_pos (inv_pos.mpr hy_pos)]
    have h1 : ‖y‖⁻¹ * ‖fderiv ℝ (id : E d → E d) y‖ ≤ ‖y‖⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hid1 (inv_nonneg.mpr hy_pos.le)
    have h2 : ‖fderiv ℝ q y‖ * ‖y‖ ≤ ‖y‖ ^ (-2 : ℝ) * ‖y‖ :=
      mul_le_mul_of_nonneg_right hq_d1_norm hy_pos.le
    rw [hy_m2_mul] at h2; linarith
  · refine (hsmul 2 le_rfl).trans ?_
    have hsum2 : (∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) * ‖iteratedFDeriv ℝ i q y‖ *
        ‖iteratedFDeriv ℝ (2 - i) (id : E d → E d) y‖) =
        |q y| * ‖iteratedFDeriv ℝ 2 (id : E d → E d) y‖ +
          2 * ‖fderiv ℝ q y‖ * ‖fderiv ℝ (id : E d → E d) y‖ +
          ‖iteratedFDeriv ℝ 2 q y‖ * ‖y‖ := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        Nat.choose_zero_right, Nat.choose_self, show (2 : ℕ).choose 1 = 2 by rfl,
        Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
        norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
      simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, Real.norm_eq_abs, id_eq]
    rw [hsum2, hid2, mul_zero, zero_add, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have h1 : 2 * ‖fderiv ℝ q y‖ * ‖fderiv ℝ (id : E d → E d) y‖ ≤ 2 * ‖y‖ ^ (-2 : ℝ) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hq_d1_norm (by norm_num)) hid1 (norm_nonneg _) (by positivity)
    have h2 : ‖fderiv ℝ (fderiv ℝ q) y‖ * ‖y‖ ≤ (4 * ‖y‖ ^ (-3 : ℝ)) * ‖y‖ :=
      mul_le_mul_of_nonneg_right hq_d2_norm hy_pos.le
    have h2' : (4 * ‖y‖ ^ (-3 : ℝ)) * ‖y‖ = 4 * ‖y‖ ^ (-2 : ℝ) := by rw [mul_assoc, hy_m3_mul]
    linarith

/-- Extending a `C^2` function `H` from `Sphere d` via `H ∘ radProj` multiplied by a `C^2` function `ψ`
that vanishes on `{y | ‖y‖ ≤ 3 / 4}` gives a globally `C^2` function on `E d` with scaled `C^2` bounds. -/
lemma radProj_mul_contDiff_bounds {d : ℕ} {H ψ : E d → ℝ}
    (hH_cd : ContDiff ℝ 2 H) (hψ_cd : ContDiff ℝ 2 ψ)
    (hψ_zero : ∀ y : E d, ‖y‖ ≤ 3 / 4 → ψ y = 0)
    {M_H M_ψ r : ℝ} (hMH : 0 ≤ M_H) (hMψ : 0 ≤ M_ψ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hH0 : ∀ ζ : Sphere d, |H ζ.1| ≤ M_H)
    (hH1 : ∀ ζ : Sphere d, ‖fderiv ℝ H ζ.1‖ ≤ M_H * r⁻¹)
    (hH2 : ∀ ζ : Sphere d, ‖iteratedFDeriv ℝ 2 H ζ.1‖ ≤ M_H * r ^ (-2 : ℝ))
    (hψ0 : ∀ y : E d, |ψ y| ≤ M_ψ)
    (hψ1 : ∀ y : E d, ‖fderiv ℝ ψ y‖ ≤ M_ψ * r⁻¹)
    (hψ2 : ∀ y : E d, ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ M_ψ * r ^ (-2 : ℝ)) :
    let F : E d → ℝ := fun y => if 1 / 2 < ‖y‖ then H (radProj y) * ψ y else 0
    ContDiff ℝ 2 F ∧
    (∀ ζ : Sphere d, F ζ.1 = H ζ.1 * ψ ζ.1) ∧
    (∀ y : E d, |F y| ≤ 256 * (M_H * M_ψ)) ∧
    (∀ y : E d, ‖fderiv ℝ F y‖ ≤ 256 * (M_H * M_ψ) * r⁻¹) ∧
    (∀ y : E d, ‖iteratedFDeriv ℝ 2 F y‖ ≤ 256 * (M_H * M_ψ) * r ^ (-2 : ℝ)) := by
  intro F
  let U_open : Set (E d) := {y : E d | 1 / 2 < ‖y‖}
  have hU_open : IsOpen U_open := isOpen_lt continuous_const continuous_norm
  have hF_in : ∀ y : E d, 1 / 2 < ‖y‖ → F =ᶠ[𝓝 y] fun z => H (radProj z) * ψ z := fun y hy =>
    Filter.eventually_of_mem (hU_open.mem_nhds hy) fun z hz => by
      dsimp only [F]; simp only [show 1 / 2 < ‖z‖ from hz, ↓reduceIte]
  have hF_out : ∀ y : E d, ‖y‖ < 3 / 4 → F =ᶠ[𝓝 y] 0 := fun y hy =>
    Filter.eventually_of_mem ((isOpen_lt continuous_norm (continuous_const (y := (3 / 4 : ℝ)))).mem_nhds hy) fun z hz => by
      have hz' : ‖z‖ < 3 / 4 := hz
      dsimp only [F]; split_ifs
      · rw [hψ_zero z hz'.le, mul_zero]; rfl
      · rfl
  have hHr_cdAt : ∀ y : E d, 1 / 2 < ‖y‖ → ContDiffAt ℝ 2 (fun z => H (radProj z)) y := fun y hy =>
    hH_cd.contDiffAt.comp y ((radProj_contDiffAt_bounds hy).1.of_le (by simp))
  have hF_cd : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : 1 / 2 < ‖y‖
    · exact ((hHr_cdAt y hy).mul hψ_cd.contDiffAt).congr_of_eventuallyEq (hF_in y hy)
    · push Not at hy
      exact contDiffAt_const.congr_of_eventuallyEq (hF_out y (by linarith))
  have hHr_bd : ∀ y : E d, 1 / 2 < ‖y‖ →
      |H (radProj y)| ≤ M_H ∧
      ‖fderiv ℝ (fun z => H (radProj z)) y‖ ≤ 4 * M_H * r⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 (fun z => H (radProj z)) y‖ ≤ 48 * M_H * r ^ (-2 : ℝ) := fun y hy => by
    have hy_ne : y ≠ 0 := norm_pos_iff.mp (by linarith)
    let ζ : Sphere d := ⟨radProj y, by rw [mem_sphere_zero_iff_norm]; exact radProj_norm_eq_one hy_ne⟩
    obtain ⟨hrp_cd, hrp1, hrp2⟩ := radProj_contDiffAt_bounds hy
    have hr1_inv : 1 ≤ r⁻¹ := one_le_inv₀ hr |>.mpr hr1
    have hr_le_m2 : r⁻¹ ≤ r ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast, ← inv_pow]
      nlinarith
    refine ⟨hH0 ζ, ?_, ?_⟩
    · have hfd : fderiv ℝ (fun z => H (radProj z)) y = (fderiv ℝ H ζ.1).comp (fderiv ℝ (radProj (d := d)) y) :=
        ((hH_cd.differentiable (by norm_num) ζ.1).hasFDerivAt.comp y
          (hrp_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [hfd]
      calc ‖(fderiv ℝ H ζ.1).comp (fderiv ℝ (radProj (d := d)) y)‖
          ≤ ‖fderiv ℝ H ζ.1‖ * ‖fderiv ℝ (radProj (d := d)) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M_H * r⁻¹) * 4 := mul_le_mul (hH1 ζ) hrp1 (norm_nonneg _) (by positivity)
        _ = 4 * M_H * r⁻¹ := by ring
    · have h1 : fderiv ℝ (H ∘ radProj (d := d)) =ᶠ[𝓝 y] fun z => (fderiv ℝ H (radProj z)).comp (fderiv ℝ (radProj (d := d)) z) := by
        filter_upwards [hU_open.mem_nhds hy] with z hz
        exact ((hH_cd.differentiable (by norm_num) (radProj z)).hasFDerivAt.comp z
          ((radProj_contDiffAt_bounds hz).1.differentiableAt (by simp)).hasFDerivAt).fderiv
      have hd1 : HasFDerivAt (fun z => fderiv ℝ H (radProj z))
          ((fderiv ℝ (fderiv ℝ H) ζ.1).comp (fderiv ℝ (radProj (d := d)) y)) y :=
        (((hH_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero ζ.1).hasFDerivAt).comp y
          (hrp_cd.differentiableAt (by simp)).hasFDerivAt
      have hd2 : HasFDerivAt (fderiv ℝ (radProj (d := d))) (fderiv ℝ (fderiv ℝ (radProj (d := d))) y) y :=
        ((hrp_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hd1.clm_comp hd2
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one (𝕜 := ℝ)]
      change ‖fderiv ℝ (fderiv ℝ (H ∘ radProj (d := d))) y‖ ≤ _
      rw [h1.fderiv_eq, hcomp.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖(fderiv ℝ H ζ.1).comp (fderiv ℝ (fderiv ℝ (radProj (d := d))) y v) +
          ((fderiv ℝ (fderiv ℝ H) ζ.1).comp (fderiv ℝ (radProj (d := d)) y) v).comp (fderiv ℝ (radProj (d := d)) y)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      have hrp2' : ‖fderiv ℝ (fderiv ℝ (radProj (d := d))) y‖ ≤ 32 := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]; exact hrp2
      have hH2' : ‖fderiv ℝ (fderiv ℝ H) ζ.1‖ ≤ M_H * r ^ (-2 : ℝ) := by
        rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]; exact hH2 ζ
      have hA : ‖(fderiv ℝ H ζ.1).comp (fderiv ℝ (fderiv ℝ (radProj (d := d))) y v)‖ ≤ 32 * M_H * r⁻¹ * ‖v‖ := by
        calc _ ≤ ‖fderiv ℝ H ζ.1‖ * ‖fderiv ℝ (fderiv ℝ (radProj (d := d))) y v‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ H ζ.1‖ * (‖fderiv ℝ (fderiv ℝ (radProj (d := d))) y‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ (radProj (d := d))) y).le_opNorm v) (norm_nonneg _)
          _ ≤ (M_H * r⁻¹) * (32 * ‖v‖) :=
              mul_le_mul (hH1 ζ) (mul_le_mul_of_nonneg_right hrp2' (norm_nonneg v)) (by positivity) (by positivity)
          _ = 32 * M_H * r⁻¹ * ‖v‖ := by ring
      have hB : ‖((fderiv ℝ (fderiv ℝ H) ζ.1).comp (fderiv ℝ (radProj (d := d)) y) v).comp (fderiv ℝ (radProj (d := d)) y)‖ ≤
          16 * M_H * r ^ (-2 : ℝ) * ‖v‖ := by
        calc _ ≤ ‖fderiv ℝ (fderiv ℝ H) ζ.1 (fderiv ℝ (radProj (d := d)) y v)‖ * ‖fderiv ℝ (radProj (d := d)) y‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ H) ζ.1‖ * (‖fderiv ℝ (radProj (d := d)) y‖ * ‖v‖)) * ‖fderiv ℝ (radProj (d := d)) y‖ :=
              mul_le_mul_of_nonneg_right
                (((fderiv ℝ (fderiv ℝ H) ζ.1).le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left ((fderiv ℝ (radProj (d := d)) y).le_opNorm v) (norm_nonneg _)))
                (norm_nonneg _)
          _ ≤ ((M_H * r ^ (-2 : ℝ)) * (4 * ‖v‖)) * 4 :=
              mul_le_mul
                (mul_le_mul hH2' (mul_le_mul_of_nonneg_right hrp1 (norm_nonneg v)) (by positivity) (by positivity))
                hrp1 (norm_nonneg _) (by positivity)
          _ = 16 * M_H * r ^ (-2 : ℝ) * ‖v‖ := by ring
      have hA' : 32 * M_H * r⁻¹ * ‖v‖ ≤ 32 * M_H * r ^ (-2 : ℝ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le_m2 (by positivity)) (norm_nonneg v)
      linarith
  have hF_bd : ∀ y : E d,
      |F y| ≤ 256 * (M_H * M_ψ) ∧
      ‖fderiv ℝ F y‖ ≤ 256 * (M_H * M_ψ) * r⁻¹ ∧
      ‖iteratedFDeriv ℝ 2 F y‖ ≤ 256 * (M_H * M_ψ) * r ^ (-2 : ℝ) := fun y => by
    by_cases hy : 1 / 2 < ‖y‖
    · obtain ⟨h0, h1, h2⟩ := hHr_bd y hy
      have hev := hF_in y hy
      have hHr_on : ContDiffOn ℝ 2 (fun z => H (radProj z)) U_open := fun z hz => (hHr_cdAt z hz).contDiffWithinAt
      have hmul : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k F y‖ ≤
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z => H (radProj z)) y‖ *
            ‖iteratedFDeriv ℝ (k - i) ψ y‖ := fun k hk => by
        rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds]
        have h := norm_iteratedFDerivWithin_smul_le hHr_on hψ_cd.contDiffOn hU_open.uniqueDiffOn hy (n := k) (by exact_mod_cast hk)
        simpa only [iteratedFDerivWithin_of_isOpen _ hU_open hy, smul_eq_mul] using h
      have hr2_eq : r⁻¹ * r⁻¹ = r ^ (-2 : ℝ) := by
        rw [← sq, inv_pow, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le]; norm_num
      refine ⟨?_, ?_, ?_⟩
      · rw [hev.eq_of_nhds, abs_mul]
        calc |H (radProj y)| * |ψ y| ≤ M_H * M_ψ := mul_le_mul h0 (hψ0 y) (abs_nonneg _) hMH
          _ ≤ 256 * (M_H * M_ψ) := by nlinarith [mul_nonneg hMH hMψ]
      · rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
        refine (hmul 1 (by omega)).trans ?_
        have hsum1 : (∑ i ∈ Finset.range 2, ((1 : ℕ).choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun z => H (radProj z)) y‖ * ‖iteratedFDeriv ℝ (1 - i) ψ y‖) =
            |H (radProj y)| * ‖fderiv ℝ ψ y‖ + ‖fderiv ℝ (fun z => H (radProj z)) y‖ * |ψ y| := by
          rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_self,
            Nat.sub_zero, Nat.sub_self, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
            norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
          simp only [Nat.cast_one, one_mul, Real.norm_eq_abs]
        rw [hsum1]
        have ha : |H (radProj y)| * ‖fderiv ℝ ψ y‖ ≤ M_H * (M_ψ * r⁻¹) :=
          mul_le_mul h0 (hψ1 y) (norm_nonneg _) hMH
        have hb : ‖fderiv ℝ (fun z => H (radProj z)) y‖ * |ψ y| ≤ (4 * M_H * r⁻¹) * M_ψ :=
          mul_le_mul h1 (hψ0 y) (abs_nonneg _) (by positivity)
        have hnn : 0 ≤ M_H * M_ψ * r⁻¹ := by positivity
        linarith only [ha, hb, hnn]
      · refine (hmul 2 le_rfl).trans ?_
        have hsum2 : (∑ i ∈ Finset.range 3, ((2 : ℕ).choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun z => H (radProj z)) y‖ * ‖iteratedFDeriv ℝ (2 - i) ψ y‖) =
            |H (radProj y)| * ‖iteratedFDeriv ℝ 2 ψ y‖ +
              2 * ‖fderiv ℝ (fun z => H (radProj z)) y‖ * ‖fderiv ℝ ψ y‖ +
              ‖iteratedFDeriv ℝ 2 (fun z => H (radProj z)) y‖ * |ψ y| := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
            Nat.choose_zero_right, Nat.choose_self, show (2 : ℕ).choose 1 = 2 by rfl,
            Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
            norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, norm_iteratedFDeriv_zero]
          simp only [Nat.cast_one, Nat.cast_ofNat, one_mul, Real.norm_eq_abs]
        rw [hsum2]
        have ha : |H (radProj y)| * ‖iteratedFDeriv ℝ 2 ψ y‖ ≤ M_H * (M_ψ * r ^ (-2 : ℝ)) :=
          mul_le_mul h0 (hψ2 y) (norm_nonneg _) hMH
        have hb : ‖fderiv ℝ (fun z => H (radProj z)) y‖ * ‖fderiv ℝ ψ y‖ ≤ (4 * M_H * r⁻¹) * (M_ψ * r⁻¹) :=
          mul_le_mul h1 (hψ1 y) (norm_nonneg _) (by positivity)
        have hc : ‖iteratedFDeriv ℝ 2 (fun z => H (radProj z)) y‖ * |ψ y| ≤ (48 * M_H * r ^ (-2 : ℝ)) * M_ψ :=
          mul_le_mul h2 (hψ0 y) (abs_nonneg _) (by positivity)
        have hb' : (4 * M_H * r⁻¹) * (M_ψ * r⁻¹) = 4 * (M_H * M_ψ) * r ^ (-2 : ℝ) := by
          calc _ = 4 * (M_H * M_ψ) * (r⁻¹ * r⁻¹) := by ring
            _ = _ := by rw [hr2_eq]
        have hnn : 0 ≤ M_H * M_ψ * r ^ (-2 : ℝ) := by positivity
        linarith only [ha, hb, hc, hb', hnn]
    · push Not at hy
      have hev := hF_out y (by linarith)
      refine ⟨by rw [hev.eq_of_nhds, Pi.zero_apply, abs_zero]; positivity,
        by rw [hev.fderiv_eq, show (0 : E d → ℝ) = fun _ => 0 from rfl, fderiv_const_apply, norm_zero]; positivity,
        by rw [(EventuallyEq.iteratedFDeriv ℝ hev 2).eq_of_nhds]
           have h0 : iteratedFDeriv ℝ 2 (0 : E d → ℝ) y = 0 := by
             rw [show (0 : E d → ℝ) = fun _ => (0 : ℝ) from rfl, iteratedFDeriv_succ_const]; rfl
           rw [h0, norm_zero]; positivity⟩
  exact ⟨hF_cd, fun ζ => by dsimp only [F]; simp only [show 1 / 2 < ‖ζ.1‖ by rw [norm_sphere_val ζ]; norm_num, ↓reduceIte, radProj_sphere],
    fun y => (hF_bd y).1, fun y => (hF_bd y).2.1, fun y => (hF_bd y).2.2⟩

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivTailBase
