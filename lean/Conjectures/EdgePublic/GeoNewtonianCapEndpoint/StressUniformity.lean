import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedCount
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergyFlat
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergyTaylor

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators ContDiff
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergyFlat
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergyTaylor

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.StressUniformity

/-! ### Section 14: Two-Window Competitor Interface and Stress Uniformity (Eq. 18) -/

/-- Eq. (17) two-window competitor inequality in equal-area chart coordinates. -/
def TwoWindowCompHyp (d : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ (c_box C17 : ℝ) (N0 : ℕ), 0 < c_box ∧ c_box ≤ 1 / 32 ∧ 0 < C17 ∧ 2 ≤ N0 ∧
    ∀ {N : ℕ}, N0 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {W : ℝ} (k_L : ℕ),
        1 ≤ W → W ^ 2 ≤ R_scale d N →
        (1 / 2 : ℝ) * W ^ ((1 : ℝ) / 10) ≤ (2 : ℝ) ^ k_L → (2 : ℝ) ^ k_L ≤ W ^ ((1 : ℝ) / 10) →
        ∀ (z_D z_B : Ed d) (T : Ed d →L[ℝ] Ed d),
          ‖boxCenter d z_D W‖ ≤ c_box * R_scale d N →
          ‖boxCenter d z_B W‖ ≤ c_box * R_scale d N →
          LinearMap.det T.toLinearMap = 1 →
          ‖T - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 8 →
          let R := R_scale d N
          let M := chartCard d hd U N x
          let pts := chartPts d hd U N x
          let A_D := chartDist d hd (R⁻¹ • boxCenter d z_D W)
          H_box d ((2 : ℝ) ^ k_L) A_D M pts (ρ_sph d) (boxSet d z_D W) ≤
            H_box d ((2 : ℝ) ^ k_L) (A_D.comp T) M pts (ρ_sph d) (boxSet d z_B W) +
            C17 * W ^ ((d : ℝ) - 1 / 20)

/-- Any CLM on `Ed d` within `r ≤ 1 / 2` of `id` is invertible with controlled inverse norm. -/
lemma clm_equiv_of_norm_sub_id_le {d : ℕ} {A : Ed d →L[ℝ] Ed d} {r : ℝ}
    (hr_nn : 0 ≤ r) (hr : r ≤ 1 / 2) (hA : ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ r) :
    ∃ e : Ed d ≃L[ℝ] Ed d,
      e.toContinuousLinearMap = A ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ (1 - r)⁻¹ ∧
      ‖e.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ r * (1 - r)⁻¹ := by
  have h1r_pos : 0 < 1 - r := by linarith
  have hlo : ∀ v : Ed d, (1 - r) * ‖v‖ ≤ ‖A v‖ := fun v => by
    have hdiff : ‖A v - v‖ ≤ r * ‖v‖ := by
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    have htri : ‖v‖ - ‖A v‖ ≤ ‖A v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (A v)
    linarith
  have hinj : Function.Injective A.toLinearMap := fun u v huv => by
    have h0 : A (u - v) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr huv
    have hle := hlo (u - v)
    rw [h0, norm_zero] at hle
    have hnu : ‖u - v‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (u - v)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnu)
  let eL : Ed d ≃ₗ[ℝ] Ed d := LinearEquiv.ofInjectiveEndo A.toLinearMap hinj
  let e : Ed d ≃L[ℝ] Ed d := eL.toContinuousLinearEquiv
  have he : e.toContinuousLinearMap = A := ContinuousLinearMap.ext fun _ => rfl
  have hinv_op : ‖e.symm.toContinuousLinearMap‖ ≤ (1 - r)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1r_pos.le) fun v => ?_
    have hv := hlo (e.symm v)
    have hAe : A (e.symm v) = v := by change e (e.symm v) = v; exact e.apply_symm_apply v
    rw [hAe] at hv
    have hmul := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr h1r_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ h1r_pos.ne', one_mul] at hmul
  have hinv_sub : ‖e.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ r * (1 - r)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hr_nn (inv_nonneg.mpr h1r_pos.le)) fun v => ?_
    have hEq : e.symm v - v = e.symm (v - A v) := by
      rw [map_sub]; congr 1
      change v = e.symm (e v)
      exact (e.symm_apply_apply v).symm
    have hdiff : ‖v - A v‖ ≤ r * ‖v‖ := by
      rw [norm_sub_rev]
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    calc ‖(e.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)) v‖
        = ‖e.symm v - v‖ := rfl
      _ = ‖e.symm (v - A v)‖ := by rw [hEq]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖v - A v‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ (1 - r)⁻¹ * (r * ‖v‖) := mul_le_mul hinv_op hdiff (norm_nonneg _) (inv_nonneg.mpr h1r_pos.le)
      _ = r * (1 - r)⁻¹ * ‖v‖ := by ring
  exact ⟨e, he, hinv_op, hinv_sub⟩

/-- Trace of the identity CLM on `Ed d` equals `d`. -/
lemma trace_id_Ed (d : ℕ) :
    LinearMap.trace ℝ (Ed d) (ContinuousLinearMap.id ℝ (Ed d)).toLinearMap = (d : ℝ) := by
  change LinearMap.trace ℝ (Ed d) (LinearMap.id) = (d : ℝ)
  rw [LinearMap.trace_id, finrank_euclideanSpace_fin]

/-- Operator-norm bound on the trace of a CLM on `Ed d`. -/
lemma abs_trace_le_mul_norm {d : ℕ} (M : Ed d →L[ℝ] Ed d) :
    |LinearMap.trace ℝ (Ed d) M.toLinearMap| ≤ (d : ℝ) * ‖M‖ := by
  let ob := EuclideanSpace.basisFun (Fin d) ℝ
  let b := ob.toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b M.toLinearMap, Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin d, |LinearMap.toMatrix b b M.toLinearMap i i|
      ≤ ∑ _i : Fin d, ‖M‖ := Finset.sum_le_sum fun i _ => by
        rw [LinearMap.toMatrix_apply]
        change |(b.repr (M (b i))) i| ≤ ‖M‖
        have hrepr : b.repr (M (b i)) i = (M (b i)).ofLp i := by
          change ob.repr (M (ob i)) i = (M (ob i)).ofLp i
          simp [ob]
        rw [hrepr]
        have hcoord : |(M (b i)).ofLp i| ≤ ‖M (b i)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (M (b i)) i
        have hbi : ‖b i‖ = 1 := ob.orthonormal.1 i
        calc |(M (b i)).ofLp i| ≤ ‖M (b i)‖ := hcoord
          _ ≤ ‖M‖ * ‖b i‖ := M.le_opNorm (b i)
          _ = ‖M‖ := by rw [hbi, mul_one]
    _ = (d : ℝ) * ‖M‖ := by simp

private lemma norm_exp_clm_le {d : ℕ} (A : Ed d →L[ℝ] Ed d) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have : CompleteSpace (Ed d →L[ℝ] Ed d) := FiniteDimensional.completeSpace ℝ _
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  have hsum_rhs : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * ‖A‖ ^ n) := by
    simpa [smul_eq_mul] using NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖A‖
  refine le_trans (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A))
    (Summable.tsum_le_tsum (fun n => ?_) (NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A) hsum_rhs)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  cases n with
  | zero =>
    rw [pow_zero, pow_zero]
    change ‖ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1
    exact ContinuousLinearMap.norm_id_le
  | succ k => exact norm_pow_le' A (Nat.succ_pos k)

/-- Exponential map deviates from the identity by at most `2 * |t|` when `‖N_op‖ ≤ 1` and `|t| ≤ 1/2`. -/
lemma norm_exp_sub_one_le {d : ℕ} {N_op : Ed d →L[ℝ] Ed d} (hN : ‖N_op‖ ≤ 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ‖NormedSpace.exp (t • N_op) - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 2 * |t| := by
  have : CompleteSpace (Ed d →L[ℝ] Ed d) := FiniteDimensional.completeSpace ℝ _
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 3) (by norm_num) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    linarith [(abs_le.mp h1).2]
  have hderiv : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      DifferentiableAt ℝ (fun u : ℝ => NormedSpace.exp (u • N_op)) s ∧
      ‖deriv (fun u : ℝ => NormedSpace.exp (u • N_op)) s‖ ≤ 2 := fun s hs => by
    have hd := hasDerivAt_exp_smul_const N_op s
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have h1 := norm_exp_clm_le (s • N_op)
    have hsn : ‖s • N_op‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr hs
      nlinarith [norm_nonneg N_op]
    have hexp_n : ‖NormedSpace.exp (s • N_op)‖ ≤ 2 := h1.trans ((Real.exp_le_exp.mpr hsn).trans hexp_half)
    calc ‖NormedSpace.exp (s • N_op) * N_op‖
        ≤ ‖NormedSpace.exp (s • N_op)‖ * ‖N_op‖ := norm_mul_le _ _
      _ ≤ 2 * 1 := mul_le_mul hexp_n hN (norm_nonneg N_op) (by norm_num)
      _ = 2 := mul_one 2
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun s hs => (hderiv s hs).1)
    (fun s hs => (hderiv s hs).2) (convex_Icc (-(1 / 2 : ℝ)) (1 / 2))
    (show (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) by constructor <;> norm_num)
    (abs_le.mp ht)
  simpa [zero_smul ℝ N_op, NormedSpace.exp_zero, ContinuousLinearMap.one_def] using hlip

/-- Elementary log-vs-power absorption: `(log (2 * W))^2 ≤ 6400 * W^(1/20)` for `W ≥ 1`. -/
lemma log_sq_two_mul_le_rpow {W : ℝ} (hW : 1 ≤ W) :
    (Real.log (2 * W)) ^ 2 ≤ 6400 * W ^ ((1 : ℝ) / 20) := by
  have hW_pos : 0 < W := by linarith
  have h2W_pos : 0 < 2 * W := by linarith
  have hlog_nn : 0 ≤ Real.log (2 * W) := Real.log_nonneg (by linarith)
  have hε : (0 : ℝ) < 1 / 40 := by norm_num
  have h1 : Real.log ((2 * W) ^ ((1 : ℝ) / 40)) ≤ (2 * W) ^ ((1 : ℝ) / 40) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2W_pos ((1 : ℝ) / 40))
    linarith
  rw [Real.log_rpow h2W_pos] at h1
  have hlog_le : Real.log (2 * W) ≤ 40 * (2 * W) ^ ((1 : ℝ) / 40) := by linarith
  have hsq : (Real.log (2 * W)) ^ 2 ≤ 1600 * (2 * W) ^ ((1 : ℝ) / 20) := by
    have h := pow_le_pow_left₀ hlog_nn hlog_le 2
    have hrp : ((2 * W) ^ ((1 : ℝ) / 40)) ^ 2 = (2 * W) ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2W_pos.le]; norm_num
    rw [mul_pow, hrp] at h
    linarith [show (40 : ℝ) ^ 2 = 1600 by norm_num]
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ 4 := by
    have hle : (2 : ℝ) ^ ((1 : ℝ) / 20) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    norm_num at hle; exact hle
  rw [Real.mul_rpow (by norm_num) hW_pos.le] at hsq
  have hW_nn : 0 ≤ W ^ ((1 : ℝ) / 20) := Real.rpow_nonneg hW_pos.le _
  nlinarith

/-- Linearity of `H_box_deriv` in its second CLM argument `B` (for bilipschitz `A`). -/
private lemma H_box_deriv_linear_second {d M : ℕ} (hd : 2 ≤ d)
    {L : ℝ} (hL : 0 < L) {A : Ed d →L[ℝ] Ed d}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4)
    (B1 B2 : Ed d →L[ℝ] Ed d) (c1 c2 : ℝ) (pts : Fin M → Ed d) (ρ : ℝ)
    (z0 : Ed d) {W : ℝ} (hW : 0 < W) :
    H_box_deriv d L A (c1 • B1 + c2 • B2) M pts ρ (boxSet d z0 W) =
      c1 * H_box_deriv d L A B1 M pts ρ (boxSet d z0 W) +
      c2 * H_box_deriv d L A B2 M pts ρ (boxSet d z0 W) := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨C_sdg, hC_sdg_pos, hC_sdg⟩ := shortK_deriv_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_int0, _, hC_int0⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 8)
  obtain ⟨hh_int, hh_le⟩ := hC_int0 hL
  let D : Set (Ed d) := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_fin : volume D < ⊤ := by rw [volume_boxSet_ennreal d z0 hW.le]; exact ENNReal.ofReal_lt_top
  have hA_bilip : ∀ v : Ed d, (3 / 4 : ℝ) * ‖v‖ ≤ ‖A v‖ ∧ ‖A v‖ ≤ (5 / 4 : ℝ) * ‖v‖ := fun v => by
    have hdiff : ‖A v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖ := by
      have := (A - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm v
      simpa using this.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg v))
    have h1 : ‖v‖ - ‖A v‖ ≤ ‖A v - v‖ := by simpa [norm_sub_rev] using norm_sub_norm_le v (A v)
    have h2 : ‖A v‖ - ‖v‖ ≤ ‖A v - v‖ := norm_sub_norm_le (A v) v
    exact ⟨by linarith, by linarith⟩
  have hind_m : Measurable (Set.indicator (Ioi 0) (shortKDeriv ((d : ℝ) - 1) L)) := by
    have hcont : ContinuousOn (shortKDeriv ((d : ℝ) - 1) L) (Ioi 0) :=
      fun r hr => (hasDerivAt_shortKDeriv hs_pos hL hr).continuousAt.continuousWithinAt
    have hp := ContinuousOn.measurable_piecewise (s := Ioi (0 : ℝ)) hcont (continuousOn_const (c := (0 : ℝ))) measurableSet_Ioi
    have heq : Set.indicator (Ioi 0) (shortKDeriv ((d : ℝ) - 1) L) =
        (Ioi 0).piecewise (shortKDeriv ((d : ℝ) - 1) L) 0 := by
      funext r; by_cases hr : r ∈ Ioi (0 : ℝ) <;> simp [Set.indicator, Set.piecewise, hr]
    rwa [heq]
  let ker : (Ed d →L[ℝ] Ed d) → Ed d → Ed d → ℝ := fun B x y =>
    if x = y then 0 else
      (shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖ / ‖A (x - y)‖) * inner ℝ (A (x - y)) (B (x - y))
  have hker_int : ∀ B : Ed d →L[ℝ] Ed d,
      (∀ x ∈ D, IntegrableOn (ker B x) D volume) ∧
      (∀ y ∈ D, IntegrableOn (fun x => ker B x y) D volume) ∧
      IntegrableOn (fun x => ∫ y in D, ker B x y) D volume := fun B => by
    have hm : Measurable (Function.uncurry (ker B)) := by
      have heq : Function.uncurry (ker B) = fun p : Ed d × Ed d =>
          if p.1 = p.2 then 0 else
            (Set.indicator (Ioi 0) (shortKDeriv ((d : ℝ) - 1) L) ‖A (p.1 - p.2)‖ / ‖A (p.1 - p.2)‖) *
              inner ℝ (A (p.1 - p.2)) (B (p.1 - p.2)) := by
        funext ⟨x, y⟩; by_cases hxy : x = y
        · simp only [Function.uncurry, ker, hxy, ↓reduceIte]
        · have hr : 0 < ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1, norm_pos_iff.mpr (sub_ne_zero.mpr hxy)]
          simp only [Function.uncurry, ker, hxy, ↓reduceIte,
            Set.indicator_of_mem (show ‖A (x - y)‖ ∈ Ioi (0 : ℝ) from hr)]
      rw [heq]
      have hAc : Continuous (fun p : Ed d × Ed d => A (p.1 - p.2)) := A.continuous.comp (subCLM (Ed d)).continuous
      have hBc : Continuous (fun p : Ed d × Ed d => B (p.1 - p.2)) := B.continuous.comp (subCLM (Ed d)).continuous
      exact measurable_const.ite (measurableSet_eq_fun measurable_fst measurable_snd)
        (((hind_m.comp hAc.norm.measurable).div hAc.norm.measurable).mul (hAc.inner hBc).measurable)
    let K_bd : ℝ := C_sdg * (2 : ℝ) ^ (d - 1) * (2 * ‖B‖)
    have hK_nn : 0 ≤ K_bd := by positivity
    have hpt : ∀ x y : Ed d, x ≠ y →
        |ker B x y| ≤ K_bd * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) := fun x y hxy => by
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hbil : (1 / 2 : ℝ) * ‖x - y‖ ≤ ‖A (x - y)‖ := by linarith [(hA_bilip (x - y)).1]
      have hr_pos : 0 < ‖A (x - y)‖ := by linarith
      dsimp [ker]; simp only [hxy, ↓reduceIte]
      have hinner : |inner ℝ (A (x - y)) (B (x - y))| ≤ (2 * ‖B‖) * ‖A (x - y)‖ ^ 2 := by
        have hBx : ‖B (x - y)‖ ≤ (2 * ‖B‖) * ‖A (x - y)‖ := by
          calc ‖B (x - y)‖ ≤ ‖B‖ * ‖x - y‖ := B.le_opNorm _
            _ ≤ ‖B‖ * (2 * ‖A (x - y)‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg B)
            _ = (2 * ‖B‖) * ‖A (x - y)‖ := by ring
        calc |inner ℝ (A (x - y)) (B (x - y))|
            ≤ ‖A (x - y)‖ * ‖B (x - y)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖A (x - y)‖ * ((2 * ‖B‖) * ‖A (x - y)‖) := mul_le_mul_of_nonneg_left hBx (norm_nonneg _)
          _ = (2 * ‖B‖) * ‖A (x - y)‖ ^ 2 := by ring
      have hsd : |‖A (x - y)‖ * shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖| ≤
          C_sdg * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2)) := by
        rw [← (hasDerivAt_shortK hs_pos hL hr_pos).deriv]; exact hC_sdg L hL ‖A (x - y)‖ hr_pos
      have hrp : ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1)) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hbil (by linarith)
        rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
        have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one], Real.rpow_natCast]
        rwa [h2] at h
      have hexp : Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2)) ≤ Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (1 / 4 : ℝ) * ‖x - y‖ ^ 2 ≤ ‖A (x - y)‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc |(shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖ / ‖A (x - y)‖) * inner ℝ (A (x - y)) (B (x - y))|
          = (|‖A (x - y)‖ * shortKDeriv ((d : ℝ) - 1) L ‖A (x - y)‖| / ‖A (x - y)‖ ^ 2) *
              |inner ℝ (A (x - y)) (B (x - y))| := by
            rw [abs_mul, abs_div, abs_mul, abs_of_pos hr_pos]; field_simp [hr_pos.ne']
        _ ≤ ((C_sdg * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2))) /
              ‖A (x - y)‖ ^ 2) * ((2 * ‖B‖) * ‖A (x - y)‖ ^ 2) :=
            mul_le_mul (div_le_div_of_nonneg_right hsd (sq_nonneg _)) hinner (abs_nonneg _) (by positivity)
        _ = C_sdg * (2 * ‖B‖) * ‖A (x - y)‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖A (x - y)‖ ^ 2) / (2 * L ^ 2)) := by
            field_simp [hr_pos.ne']
        _ ≤ C_sdg * (2 * ‖B‖) * ((2 : ℝ) ^ (d - 1) * ‖x - y‖ ^ (-((d : ℝ) - 1))) *
              Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrp (by positivity)) hexp (Real.exp_pos _).le (by positivity)
        _ = K_bd * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) := by dsimp [K_bd]; ring
    have hy_i : ∀ x ∈ D, IntegrableOn (ker B x) D volume := fun x _ => by
      have hdom := ((hh_int.comp_sub_left x).const_mul K_bd).integrableOn (s := D)
      refine hdom.mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)] with y hne
      rw [Real.norm_eq_abs]; exact hpt x y (Ne.symm hne)
    have hx_i : ∀ y ∈ D, IntegrableOn (fun x => ker B x y) D volume := fun y _ => by
      have hdom := ((hh_int.comp_sub_right y).const_mul K_bd).integrableOn (s := D)
      refine hdom.mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D y)] with x hne
      rw [Real.norm_eq_abs]; exact hpt x y hne
    have hd_i : IntegrableOn (fun x => ∫ y in D, ker B x y) D volume := by
      have hmd : AEStronglyMeasurable (fun x => ∫ y in D, ker B x y) (volume.restrict D) :=
        (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict D)).aestronglyMeasurable
      refine IntegrableOn.of_bound hD_fin hmd (K_bd * (C_int0 * L)) ?_
      filter_upwards [ae_restrict_mem hDm] with x hx
      rw [Real.norm_eq_abs]
      have hdom := ((hh_int.comp_sub_left x).const_mul K_bd).integrableOn (s := D)
      calc |∫ y in D, ker B x y|
          ≤ ∫ y in D, ‖ker B x y‖ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := ker B x)
        _ ≤ ∫ y in D, K_bd * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) := by
            refine integral_mono_ae (hy_i x hx).norm hdom ?_
            filter_upwards [compl_mem_ae_iff.mpr (volume_restrict_singleton_zero (by omega) D x)] with y hne
            rw [Real.norm_eq_abs]; exact hpt x y (Ne.symm hne)
        _ = K_bd * ∫ y in D, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) :=
            integral_const_mul _ _
        _ ≤ K_bd * (C_int0 * L) := by
            refine mul_le_mul_of_nonneg_left ?_ hK_nn
            calc ∫ y in D, _ ≤ ∫ y : Ed d, _ := setIntegral_le_integral (hh_int.comp_sub_left x)
                    (Eventually.of_forall fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le)
              _ = ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2)) :=
                  integral_sub_left_eq_self
                    (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2))) volume x
              _ ≤ C_int0 * L := hh_le
    exact ⟨hy_i, hx_i, hd_i⟩
  have hker_eq : ker (c1 • B1 + c2 • B2) = fun x y => c1 * ker B1 x y + c2 * ker B2 x y := by
    funext x y; by_cases hxy : x = y
    · simp [ker, hxy]
    · simp only [ker, hxy, ↓reduceIte, add_apply, smul_apply, inner_add_right, real_inner_smul_right]
      ring
  have hi1 := hker_int B1
  have hi2 := hker_int B2
  unfold H_box_deriv
  change bivSignedOffDiag d M pts ρ D (ker (c1 • B1 + c2 • B2)) =
    c1 * bivSignedOffDiag d M pts ρ D (ker B1) + c2 * bivSignedOffDiag d M pts ρ D (ker B2)
  rw [hker_eq]
  have hadd := bivSignedOffDiag_add (M := M) (pts := pts) (ρ := ρ)
    (fun x hx => (hi1.1 x hx).const_mul c1) (fun x hx => (hi2.1 x hx).const_mul c2)
    (fun y hy => (hi1.2.1 y hy).const_mul c1) (fun y hy => (hi2.2.1 y hy).const_mul c2)
    (show IntegrableOn (fun x => ∫ y in D, c1 * ker B1 x y) D volume by
      simp_rw [integral_const_mul]; exact hi1.2.2.const_mul c1)
    (show IntegrableOn (fun x => ∫ y in D, c2 * ker B2 x y) D volume by
      simp_rw [integral_const_mul]; exact hi2.2.2.const_mul c2) hDm
  rw [hadd, bivSignedOffDiag_smul (M := M) (pts := pts) (ρ := ρ) (S := D) c1 (ker B1),
    bivSignedOffDiag_smul (M := M) (pts := pts) (ρ := ρ) (S := D) c2 (ker B2)]

private lemma clm_comp_sub_id_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E_op A_op : F →L[ℝ] F}
    (hE : ‖E_op - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 8)
    (hA : ‖A_op - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 32) :
    ‖E_op.comp A_op - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 4 := by
  have heq : E_op.comp A_op - ContinuousLinearMap.id ℝ F =
      (E_op - ContinuousLinearMap.id ℝ F).comp A_op + (A_op - ContinuousLinearMap.id ℝ F) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, sub_add_sub_cancel]
  rw [heq]
  have hA54 : ‖A_op‖ ≤ 5 / 4 := by
    have h2 := norm_add_le (A_op - ContinuousLinearMap.id ℝ F) (ContinuousLinearMap.id ℝ F)
    rw [sub_add_cancel] at h2
    have hid : ‖ContinuousLinearMap.id ℝ F‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith only [h2, hid, hA]
  have hmul := mul_le_mul hE hA54 (norm_nonneg A_op) (by norm_num)
  have htri := (norm_add_le ((E_op - ContinuousLinearMap.id ℝ F).comp A_op)
    (A_op - ContinuousLinearMap.id ℝ F)).trans
    (add_le_add (ContinuousLinearMap.opNorm_comp_le (E_op - ContinuousLinearMap.id ℝ F) A_op) le_rfl)
  linarith only [htri, hmul, hA]

/-- Small-`W` branch of `stress_uniformity_traceless`. -/
private lemma stress_uniformity_traceless_small {d : ℕ}
    {C_H C_tay C17 : ℝ} (hC_H_pos : 0 < C_H) (hC_tay_pos : 0 < C_tay) (hC17_pos : 0 < C17)
    {M : ℕ} {pts : Fin M → Ed d} {W : ℝ} (k_L : ℕ) (hW_pos : 0 < W)
    {z_D : Ed d} {A_D : Ed d →L[ℝ] Ed d}
    (hA_D_32 : ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 32)
    (hC_H_D : ∀ A : Ed d →L[ℝ] Ed d, ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
      |H_box d ((2 : ℝ) ^ k_L) A M pts (ρ_sph d) (boxSet d z_D W)| ≤ C_H * W ^ d)
    (hC_tay_D : ∀ (N_op : Ed d →L[ℝ] Ed d) (t : ℝ), ‖N_op‖ ≤ 1 → |t| ≤ 1 / 16 →
      |H_box d ((2 : ℝ) ^ k_L) ((NormedSpace.exp (t • N_op)).comp A_D) M pts (ρ_sph d) (boxSet d z_D W) -
        H_box d ((2 : ℝ) ^ k_L) A_D M pts (ρ_sph d) (boxSet d z_D W) -
        t * H_box_deriv d ((2 : ℝ) ^ k_L) A_D (N_op.comp A_D) M pts (ρ_sph d) (boxSet d z_D W)| ≤
        C_tay * t ^ 2 * W ^ d)
    (N_op : Ed d →L[ℝ] Ed d) (hN_op : ‖N_op‖ ≤ 1)
    (hW_lt : W < (64 : ℝ) ^ (40 : ℕ)) :
    let W_big : ℝ := (64 : ℝ) ^ (40 : ℕ)
    let C_tr0 : ℝ := 2 * (C_tay + C17 + (32 * C_H + C_tay) * W_big ^ ((1 : ℝ) / 40))
    |H_box_deriv d ((2 : ℝ) ^ k_L) A_D (N_op.comp A_D) M pts (ρ_sph d) (boxSet d z_D W)| ≤
      C_tr0 * W ^ ((d : ℝ) - 1 / 40) := by
  intro W_big C_tr0
  have hA_D_4 : ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 := hA_D_32.trans (by norm_num)
  have hWbig_nn : 0 ≤ W_big := pow_nonneg (by norm_num : (0 : ℝ) ≤ 64) 40
  let E16 : Ed d →L[ℝ] Ed d := NormedSpace.exp ((1 / 16 : ℝ) • N_op)
  have hE16_sub : ‖E16.comp A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 := by
    have h1 : ‖E16 - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 2 * |(1 / 16 : ℝ)| :=
      norm_exp_sub_one_le hN_op (t := 1 / 16) (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] at h1
    exact clm_comp_sub_id_le (by linarith only [h1]) hA_D_32
  set val1 := H_box d ((2 : ℝ) ^ k_L) (E16.comp A_D) M pts (ρ_sph d) (boxSet d z_D W)
  set val0 := H_box d ((2 : ℝ) ^ k_L) A_D M pts (ρ_sph d) (boxSet d z_D W)
  set valD := H_box_deriv d ((2 : ℝ) ^ k_L) A_D (N_op.comp A_D) M pts (ρ_sph d) (boxSet d z_D W)
  have hHb1 : |val1| ≤ C_H * W ^ d := hC_H_D (E16.comp A_D) hE16_sub
  have hHb2 : |val0| ≤ C_H * W ^ d := hC_H_D A_D hA_D_4
  have htay16 : |val1 - val0 - (1 / 16 : ℝ) * valD| ≤ C_tay * (1 / 16 : ℝ) ^ 2 * W ^ d :=
    hC_tay_D N_op (1 / 16) hN_op (by norm_num : |(1 / 16 : ℝ)| ≤ 1 / 16)
  have h16_bd : |valD| ≤ (32 * C_H + C_tay) * W ^ d := by
    have htri := abs_le.mp htay16; have hb1 := abs_le.mp hHb1; have hb2 := abs_le.mp hHb2
    have hCW_nn : 0 ≤ C_tay * W ^ d := mul_nonneg hC_tay_pos.le (pow_nonneg hW_pos.le d)
    rw [abs_le]; constructor <;> linarith only [htri.1, htri.2, hb1.1, hb1.2, hb2.1, hb2.2, hCW_nn]
  have hW_pow : W ^ d ≤ W_big ^ ((1 : ℝ) / 40) * W ^ ((d : ℝ) - 1 / 40) := by
    have hle := Real.rpow_le_rpow hW_pos.le hW_lt.le (by norm_num : (0 : ℝ) ≤ 1 / 40)
    have hEq : W ^ ((1 : ℝ) / 40) * W ^ ((d : ℝ) - 1 / 40) = W ^ d := by
      rw [← Real.rpow_add hW_pos, show (1 : ℝ) / 40 + ((d : ℝ) - 1 / 40) = (d : ℝ) by ring, Real.rpow_natCast]
    rw [← hEq]; exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hW_pos.le _)
  have hC_le : (32 * C_H + C_tay) * W_big ^ ((1 : ℝ) / 40) ≤ C_tr0 := by
    have hnn : 0 ≤ (32 * C_H + C_tay) * W_big ^ ((1 : ℝ) / 40) :=
      mul_nonneg (by linarith only [hC_H_pos, hC_tay_pos]) (Real.rpow_nonneg hWbig_nn _)
    dsimp [C_tr0]; linarith only [hC_tay_pos, hC17_pos, hnn]
  calc |valD|
      ≤ (32 * C_H + C_tay) * (W_big ^ ((1 : ℝ) / 40) * W ^ ((d : ℝ) - 1 / 40)) :=
        h16_bd.trans (mul_le_mul_of_nonneg_left hW_pow (by positivity))
    _ = ((32 * C_H + C_tay) * W_big ^ ((1 : ℝ) / 40)) * W ^ ((d : ℝ) - 1 / 40) := by ring
    _ ≤ C_tr0 * W ^ ((d : ℝ) - 1 / 40) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hW_pos.le _)

/-- Traceless stress-derivative bound extracted from `stress_uniformity` to keep build fast. -/
private lemma stress_uniformity_traceless {d : ℕ} (hd : 2 ≤ d)
    {c_box C17 C_H C_tay C12_flat : ℝ}
    (hC17_pos : 0 < C17) (hC_H_pos : 0 < C_H) (hC_tay_pos : 0 < C_tay)
    {M : ℕ} {pts : Fin M → Ed d}
    (hsep : ∀ p q : Fin M, p ≠ q → c_sep d / 2 ≤ ‖pts p - pts q‖)
    {R W : ℝ} (k_L : ℕ) (hR_pos : 0 < R) (hW1 : 1 ≤ W) (hR64_ge1 : 1 ≤ R / 64)
    (hdW_le_R64 : (d : ℝ) * W ≤ R / 64)
    (hCC : CoarseCountHyp d M pts (ρ_sph d) (R / 16) (R / 64) C12_flat)
    {z_D : Ed d} {A_D : Ed d →L[ℝ] Ed d}
    (hz_D_box : ‖boxCenter d z_D W‖ ≤ c_box * R)
    (hdom_D : ‖boxCenter d z_D W‖ + 6 * ((d : ℝ) * W) ≤ R / 16)
    (hA_D_32 : ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 32)
    (hdet_AD : LinearMap.det A_D.toLinearMap = 1)
    (hcomp17_D : ∀ T : Ed d →L[ℝ] Ed d, LinearMap.det T.toLinearMap = 1 →
      ‖T - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 8 →
      H_box d ((2 : ℝ) ^ k_L) A_D M pts (ρ_sph d) (boxSet d z_D W) ≤
        H_box d ((2 : ℝ) ^ k_L) (A_D.comp T) M pts (ρ_sph d) (boxSet d z_D W) + C17 * W ^ ((d : ℝ) - 1 / 20))
    (hC_H_D : ∀ A : Ed d →L[ℝ] Ed d, ‖A - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 →
      |H_box d ((2 : ℝ) ^ k_L) A M pts (ρ_sph d) (boxSet d z_D W)| ≤ C_H * W ^ d)
    (hC_tay_D : ∀ (N_op : Ed d →L[ℝ] Ed d) (t : ℝ), ‖N_op‖ ≤ 1 → |t| ≤ 1 / 16 →
      |H_box d ((2 : ℝ) ^ k_L) ((NormedSpace.exp (t • N_op)).comp A_D) M pts (ρ_sph d) (boxSet d z_D W) -
        H_box d ((2 : ℝ) ^ k_L) A_D M pts (ρ_sph d) (boxSet d z_D W) -
        t * H_box_deriv d ((2 : ℝ) ^ k_L) A_D (N_op.comp A_D) M pts (ρ_sph d) (boxSet d z_D W)| ≤
        C_tay * t ^ 2 * W ^ d)
    (N_op : Ed d →L[ℝ] Ed d) (hN_op : ‖N_op‖ ≤ 1)
    (htr0 : LinearMap.trace ℝ (Ed d) N_op.toLinearMap = 0) :
    let W_big : ℝ := (64 : ℝ) ^ (40 : ℕ)
    let C_tr0 : ℝ := 2 * (C_tay + C17 + (32 * C_H + C_tay) * W_big ^ ((1 : ℝ) / 40))
    |H_box_deriv d ((2 : ℝ) ^ k_L) A_D (N_op.comp A_D) M pts (ρ_sph d) (boxSet d z_D W)| ≤
      C_tr0 * W ^ ((d : ℝ) - 1 / 40) := by
  let _ := hd; let _ := hsep; let _ := hR_pos; let _ := hR64_ge1
  let _ := hdW_le_R64; let _ := hCC; let _ := hz_D_box; let _ := hdom_D
  intro W_big C_tr0
  have hW_pos : 0 < W := by linarith
  let L : ℝ := (2 : ℝ) ^ k_L
  let D : Set (Ed d) := boxSet d z_D W
  have hA_D_4 : ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 := hA_D_32.trans (by norm_num)
  have hA_D_op : ‖A_D‖ ≤ 2 := by
    have h1 := norm_add_le (A_D - ContinuousLinearMap.id ℝ (Ed d)) (ContinuousLinearMap.id ℝ (Ed d))
    have hid : ‖ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    simp only [sub_add_cancel] at h1; linarith
  obtain ⟨eA, heA, heA_inv_op, _⟩ :=
    clm_equiv_of_norm_sub_id_le (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num) hA_D_32
  have hAinv_op : ‖eA.symm.toContinuousLinearMap‖ ≤ 2 := heA_inv_op.trans (by norm_num)
  have hdet_Ainv : LinearMap.det eA.symm.toContinuousLinearMap.toLinearMap = 1 := by
    have hmul : eA.symm.toContinuousLinearMap.toLinearMap * A_D.toLinearMap = 1 :=
      LinearMap.ext fun v => by change eA.symm (A_D v) = v; rw [← heA]; exact eA.symm_apply_apply v
    have h1 := congrArg LinearMap.det hmul
    rw [map_mul, map_one, hdet_AD, mul_one] at h1; exact h1
  have hWbig_nn : 0 ≤ W_big := pow_nonneg (by norm_num : (0 : ℝ) ≤ 64) 40
  by_cases hW_big : W_big ≤ W
  · let t : ℝ := W ^ (-(1 : ℝ) / 40)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hW_pos _
    have ht_le_64 : t ≤ 1 / 64 := by
      have h1 : W ^ (-(1 : ℝ) / 40) ≤ W_big ^ (-(1 : ℝ) / 40) :=
        Real.rpow_le_rpow_of_nonpos (z := -(1 : ℝ) / 40) (pow_pos (by norm_num : (0 : ℝ) < 64) 40) hW_big (by norm_num)
      have h2 : W_big ^ (-(1 : ℝ) / 40) = 1 / 64 := by
        dsimp [W_big]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64),
          show ((40 : ℕ) : ℝ) * (-(1 : ℝ) / 40) = -1 by norm_num, Real.rpow_neg_one]
        norm_num
      exact h1.trans_eq h2
    have hone_side : ∀ s : ℝ, |s| = t →
        -(s * H_box_deriv d L A_D (N_op.comp A_D) M pts (ρ_sph d) D) ≤ (C_tay + C17) * t ^ 2 * W ^ d := fun s hs_abs => by
      have hs_16 : |s| ≤ 1 / 16 := by linarith
      have hs_half : |s| ≤ 1 / 2 := by linarith
      let E_s : Ed d →L[ℝ] Ed d := NormedSpace.exp (s • N_op)
      let T_s : Ed d →L[ℝ] Ed d := (eA.symm.toContinuousLinearMap.comp E_s).comp A_D
      have hAT : A_D.comp T_s = E_s.comp A_D := ContinuousLinearMap.ext fun v => by
        change A_D (eA.symm (E_s (A_D v))) = E_s (A_D v); rw [← heA]; exact eA.apply_symm_apply _
      have hdet_Ts : LinearMap.det T_s.toLinearMap = 1 := by
        have h1 : T_s.toLinearMap = (eA.symm.toContinuousLinearMap.toLinearMap * E_s.toLinearMap) * A_D.toLinearMap := rfl
        rw [h1, map_mul, map_mul, hdet_Ainv, hdet_AD, det_exp_eq_one_of_trace_zero N_op htr0 s, mul_one, mul_one]
      have hTs_sub : ‖T_s - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 8 := by
        have heq : T_s - ContinuousLinearMap.id ℝ (Ed d) =
            (eA.symm.toContinuousLinearMap.comp (E_s - ContinuousLinearMap.id ℝ (Ed d))).comp A_D :=
          ContinuousLinearMap.ext fun v => by
            change eA.symm (E_s (A_D v)) - v = eA.symm (E_s (A_D v) - A_D v)
            rw [map_sub]; congr 1; rw [← heA]; exact (eA.symm_apply_apply v).symm
        rw [heq]
        have hE_sub := norm_exp_sub_one_le hN_op hs_half
        calc _ ≤ ‖eA.symm.toContinuousLinearMap.comp (E_s - ContinuousLinearMap.id ℝ (Ed d))‖ * ‖A_D‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖eA.symm.toContinuousLinearMap‖ * ‖E_s - ContinuousLinearMap.id ℝ (Ed d)‖) * ‖A_D‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ (2 * (2 * |s|)) * 2 :=
              mul_le_mul (mul_le_mul hAinv_op hE_sub (norm_nonneg _) (by norm_num)) hA_D_op (norm_nonneg _) (by positivity)
          _ ≤ 1 / 8 := by linarith
      have h17_s := hcomp17_D T_s hdet_Ts hTs_sub
      rw [hAT] at h17_s
      have htay_s := hC_tay_D N_op s hN_op hs_16
      have hs2 : s ^ 2 = t ^ 2 := by rw [← sq_abs, hs_abs]
      have ht2_W : W ^ ((d : ℝ) - 1 / 20) = t ^ 2 * W ^ d := by
        dsimp [t]
        rw [← Real.rpow_natCast W d, ← Real.rpow_natCast (W ^ (-(1 : ℝ) / 40)) 2,
          ← Real.rpow_mul hW_pos.le, ← Real.rpow_add hW_pos]
        congr 1; norm_num; ring
      have htay_hi := (abs_le.mp htay_s).2
      rw [hs2] at htay_hi; rw [ht2_W] at h17_s
      linarith only [h17_s, htay_hi]
    have hp := hone_side t (abs_of_pos ht_pos)
    have hm := hone_side (-t) (by rw [abs_neg, abs_of_pos ht_pos])
    let X : ℝ := H_box_deriv d L A_D (N_op.comp A_D) M pts (ρ_sph d) D
    have hlo : -((C_tay + C17) * t ^ 2 * W ^ d) ≤ t * X := by
      have h1 : -((-t) * X) = t * X := by ring
      linarith only [hp, hm, h1]
    have hhi : t * X ≤ (C_tay + C17) * t ^ 2 * W ^ d := by
      have h1 : -((-t) * X) = t * X := by ring
      linarith only [hm, h1]
    have hdiv : |X| ≤ (C_tay + C17) * t * W ^ d := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hmul := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr ht_pos.le)
        have hl : t⁻¹ * -((C_tay + C17) * t ^ 2 * W ^ d) = -((C_tay + C17) * t * W ^ d) := by field_simp [ht_pos.ne']
        have hr : t⁻¹ * (t * X) = X := by field_simp [ht_pos.ne']
        linarith only [hmul, hl, hr]
      · have hmul := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr ht_pos.le)
        have hl : t⁻¹ * (t * X) = X := by field_simp [ht_pos.ne']
        have hr : t⁻¹ * ((C_tay + C17) * t ^ 2 * W ^ d) = (C_tay + C17) * t * W ^ d := by field_simp [ht_pos.ne']
        linarith only [hmul, hl, hr]
    have htW : t * W ^ d = W ^ ((d : ℝ) - 1 / 40) := by
      dsimp [t]; rw [← Real.rpow_natCast W d, ← Real.rpow_add hW_pos]; congr 1; ring
    have hC_le : C_tay + C17 ≤ C_tr0 := by
      have hnn : 0 ≤ (32 * C_H + C_tay) * W_big ^ ((1 : ℝ) / 40) :=
        mul_nonneg (by linarith only [hC_H_pos, hC_tay_pos]) (Real.rpow_nonneg hWbig_nn _)
      dsimp [C_tr0]; linarith only [hC_tay_pos, hC17_pos, hnn]
    rw [mul_assoc, htW] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hW_pos.le _))
  · push Not at hW_big
    exact stress_uniformity_traceless_small hC_H_pos hC_tay_pos hC17_pos k_L hW_pos hA_D_32
      hC_H_D hC_tay_D N_op hN_op hW_big

/-- Stress uniformity (Eq. 18): from the two-window competitor inequality (Eq. 17),
the box stress derivative `H_D'(A_D)[M_op ∘ A_D]` is asymptotically isotropic:
`-((d - 1) / d) * q_W * W^d * tr(M_op) + O(W^(d - 1/40))`. -/
theorem stress_uniformity (d : ℕ) (hd : 2 ≤ d) (h17 : TwoWindowCompHyp d hd) :
    ∃ (c_str C_q C18 : ℝ) (N0 : ℕ), 0 < c_str ∧ c_str ≤ 1 / 32 ∧ 0 < C_q ∧ 0 < C18 ∧ 2 ≤ N0 ∧
      ∀ {N : ℕ}, N0 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
        ∀ (U : E d ≃ₗᵢ[ℝ] E d) {W : ℝ} (k_L : ℕ),
          1 ≤ W → W ^ 2 ≤ R_scale d N →
          (1 / 2 : ℝ) * W ^ ((1 : ℝ) / 10) ≤ (2 : ℝ) ^ k_L → (2 : ℝ) ^ k_L ≤ W ^ ((1 : ℝ) / 10) →
          ∃ q_W : ℝ, |q_W| ≤ C_q ∧
            ∀ (z_D : Ed d) (M_op : Ed d →L[ℝ] Ed d),
              ‖boxCenter d z_D W‖ ≤ c_str * R_scale d N →
              ‖M_op‖ ≤ 1 →
              let R := R_scale d N
              let M := chartCard d hd U N x
              let pts := chartPts d hd U N x
              let A_D := chartDist d hd (R⁻¹ • boxCenter d z_D W)
              |H_box_deriv d ((2 : ℝ) ^ k_L) A_D (M_op.comp A_D) M pts (ρ_sph d) (boxSet d z_D W) +
                (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d *
                  LinearMap.trace ℝ (Ed d) M_op.toLinearMap| ≤
                C18 * W ^ ((d : ℝ) - 1 / 40) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨c_box, C17, N0_17, hc_box_pos, hc_box_le, hC17_pos, hN0_17, hcomp17⟩ := h17
  obtain ⟨C_dist, hC_dist_pos, hC_dist⟩ := norm_chartDist_sub_id d hd
  obtain ⟨C12_flat, hC12_pos, hC12_flat⟩ := chartPts_coarseCountHyp d hd
  have hc_sep_half : 0 < c_sep d / 2 := half_pos (c_sep_pos hd)
  obtain ⟨C_H, hC_H_pos, hC_H⟩ := H_box_bound d hd hc_sep_half (ρ_sph_pos d) hC12_pos
  obtain ⟨C_tr, hC_tr_pos, hC_tr⟩ := H_box_deriv_trace d hd hc_sep_half (ρ_sph_pos d) hC12_pos
  obtain ⟨C_tay, hC_tay_pos, hC_tay⟩ := H_box_exp_taylor d hd hc_sep_half (ρ_sph_pos d) hC12_pos
  let c_str : ℝ := min c_box (min (1 / 32) (1 / (32 * C_dist)))
  have hc_str_pos : 0 < c_str := by positivity
  have hc_str_le_box : c_str ≤ c_box := min_le_left _ _
  have hc_str_le_32 : c_str ≤ 1 / 32 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_str_le_dist : c_str ≤ 1 / (32 * C_dist) := (min_le_right _ _).trans (min_le_right _ _)
  -- Threshold `N0` ensuring `R_scale d N ≥ max 64 ((384 * d)^2)` so `W ≤ √R` implies `6 * d * W ≤ R / 64`
  let R_min : ℝ := max 64 ((384 * (d : ℝ)) ^ 2)
  let N0 : ℕ := max N0_17 (Nat.ceil (R_min ^ d) + 2)
  let W_big : ℝ := (64 : ℝ) ^ (40 : ℕ)
  let C_tr0 : ℝ := 2 * (C_tay + C17 + (32 * C_H + C_tay) * W_big ^ ((1 : ℝ) / 40))
  let C18 : ℝ := 2 * C_tr0 + 12800 * C_tr + ((d : ℝ) - 1) * C17
  refine ⟨c_str, C_H, C18, N0, hc_str_pos, hc_str_le_32, hC_H_pos, by positivity,
    le_trans hN0_17 (le_max_left _ _), fun {N} hN {x} hx U {W} k_L hW1 hW2 hL_lo hL_hi => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN17 : N0_17 ≤ N := le_trans (le_max_left _ _) hN
  let R : ℝ := R_scale d N
  have hR_pos : 0 < R := R_scale_pos (by omega)
  have hR_ge : R_min ≤ R := by
    have hN_ge : R_min ^ d ≤ (N : ℝ) := by
      have h1 : Nat.ceil (R_min ^ d) ≤ N := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hRd : R ^ d = (N : ℝ) := R_scale_pow_d (by omega) (by omega)
    by_contra hlt; push Not at hlt
    have hpow : R ^ d < R_min ^ d := pow_lt_pow_left₀ hlt hR_pos.le (by omega)
    linarith
  have hW_pos : 0 < W := by linarith
  have hW_le_sqrt : W ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq hW_pos.le]; exact Real.sqrt_le_sqrt hW2
  have h6dW : 6 * ((d : ℝ) * W) ≤ R / 64 := by
    have hR_ge2 : (384 * (d : ℝ)) ^ 2 ≤ R := (le_max_right _ _).trans hR_ge
    have hsqrt_ge : 384 * (d : ℝ) ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 384 * (d : ℝ))]; exact Real.sqrt_le_sqrt hR_ge2
    have hR_sq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt hR_pos.le
    have h1 : 384 * (d : ℝ) * W ≤ Real.sqrt R * Real.sqrt R :=
      mul_le_mul hsqrt_ge hW_le_sqrt hW_pos.le (Real.sqrt_nonneg _)
    linarith
  have hdW_le_R64 : (d : ℝ) * W ≤ R / 64 := by linarith [mul_pos hd_pos hW_pos]
  have hR64_ge1 : 1 ≤ R / 64 := by
    have : (64 : ℝ) ≤ R := (le_max_left _ _).trans hR_ge
    linarith
  let L : ℝ := (2 : ℝ) ^ k_L
  have hL1 : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL_pos : 0 < L := by linarith
  have hLW : L ≤ W := by
    have h1 : W ^ ((1 : ℝ) / 10) ≤ W ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hW1 (by norm_num)
    rw [Real.rpow_one] at h1
    exact hL_hi.trans h1
  let M : ℕ := chartCard d hd U N x
  let pts : Fin M → Ed d := chartPts d hd U N x
  have hsep := chartPts_separation hd hN2 U hx
  have hCC := hC12_flat hN2 U hx
  -- Reference box centered at `0` so `boxCenter d z_ref W = 0` and `chartDist 0 = id`!
  let z_ref : Ed d := WithLp.toLp 2 (fun _ : Fin d => -(W / 2))
  have hz_ref_c : boxCenter d z_ref W = 0 := by
    ext i; simp [boxCenter, z_ref]
  have hA_ref : chartDist d hd (R⁻¹ • boxCenter d z_ref W) = ContinuousLinearMap.id ℝ (Ed d) := by
    rw [hz_ref_c, smul_zero]; exact chartDist_zero d hd
  let q_W : ℝ := H_box d L (ContinuousLinearMap.id ℝ (Ed d)) M pts (ρ_sph d) (boxSet d z_ref W) / W ^ d
  have hq_bd : |q_W| ≤ C_H := by
    have hdom_ref : ‖boxCenter d z_ref W‖ + 6 * ((d : ℝ) * W) ≤ R / 16 := by
      rw [hz_ref_c, norm_zero, zero_add]; linarith
    have hHb := hC_H M pts hsep (R / 16) (R / 64) hR64_ge1 hCC z_ref k_L
      (ContinuousLinearMap.id ℝ (Ed d)) hW1 hdW_le_R64 hdom_ref (by simp)
    dsimp [q_W]
    rw [abs_div, abs_of_pos (pow_pos hW_pos d), div_le_iff₀ (pow_pos hW_pos d)]
    exact hHb
  refine ⟨q_W, hq_bd, fun z_D M_op hz_D hM_op => ?_⟩
  dsimp only
  let D : Set (Ed d) := boxSet d z_D W
  let u_D : Ed d := R⁻¹ • boxCenter d z_D W
  let A_D : Ed d →L[ℝ] Ed d := chartDist d hd u_D
  have hu_D_le : ‖u_D‖ ≤ c_str := by
    dsimp [u_D]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    calc R⁻¹ * ‖boxCenter d z_D W‖ ≤ R⁻¹ * (c_str * R) :=
          mul_le_mul_of_nonneg_left hz_D (inv_nonneg.mpr hR_pos.le)
      _ = c_str := by field_simp [hR_pos.ne']
  have hu_D_8 : ‖u_D‖ ≤ 1 / 8 := hu_D_le.trans (hc_str_le_32.trans (by norm_num))
  have hA_D_32 : ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 32 := by
    have h1 := hC_dist u_D hu_D_8
    have h2 : C_dist * ‖u_D‖ ≤ C_dist * (1 / (32 * C_dist)) :=
      mul_le_mul_of_nonneg_left (hu_D_le.trans hc_str_le_dist) hC_dist_pos.le
    have h3 : C_dist * (1 / (32 * C_dist)) = 1 / 32 := by field_simp [hC_dist_pos.ne']
    linarith
  have hA_D_8 : ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 8 := hA_D_32.trans (by norm_num)
  have hA_D_4 : ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 4 := hA_D_32.trans (by norm_num)
  have hA_D_op : ‖A_D‖ ≤ 2 := by
    have h1 : ‖A_D‖ ≤ ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ + ‖ContinuousLinearMap.id ℝ (Ed d)‖ := by
      simpa [sub_add_cancel] using norm_add_le (A_D - ContinuousLinearMap.id ℝ (Ed d)) (ContinuousLinearMap.id ℝ (Ed d))
    have hid : ‖ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  have hdom_D : ‖boxCenter d z_D W‖ + 6 * ((d : ℝ) * W) ≤ R / 16 := by
    have : ‖boxCenter d z_D W‖ ≤ R / 32 :=
      (hz_D.trans (mul_le_mul_of_nonneg_right hc_str_le_32 hR_pos.le)).trans_eq (by ring)
    linarith
  have hdet_AD : LinearMap.det A_D.toLinearMap = 1 :=
    chartDist_det_eq_one d hd (hu_D_8.trans_lt (by norm_num))
  obtain ⟨eA, heA, heA_inv_op, heA_inv_sub⟩ :=
    clm_equiv_of_norm_sub_id_le (by norm_num : (0 : ℝ) ≤ 1 / 32) (by norm_num) hA_D_32
  have hAinv_op : ‖eA.symm.toContinuousLinearMap‖ ≤ 2 := heA_inv_op.trans (by norm_num)
  have hAinv_sub : ‖eA.symm.toContinuousLinearMap - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 8 :=
    heA_inv_sub.trans (by norm_num)
  have hdet_Ainv : LinearMap.det eA.symm.toContinuousLinearMap.toLinearMap = 1 := by
    have hmul : eA.symm.toContinuousLinearMap.toLinearMap * A_D.toLinearMap = 1 := by
      refine LinearMap.ext fun v => ?_
      change eA.symm (A_D v) = v; rw [← heA]; exact eA.symm_apply_apply v
    have h1 := congrArg LinearMap.det hmul
    rw [map_mul, map_one, hdet_AD, mul_one] at h1
    exact h1
  -- Step 1: Uniform box energy `|H_D(A_D) - q_W * W^d| ≤ C17 * W^(d - 1/20)`!
  have hH_unif : |H_box d L A_D M pts (ρ_sph d) D - q_W * W ^ d| ≤ C17 * W ^ ((d : ℝ) - 1 / 20) := by
    have hqW_eq : q_W * W ^ d = H_box d L (ContinuousLinearMap.id ℝ (Ed d)) M pts (ρ_sph d) (boxSet d z_ref W) :=
      div_mul_cancel₀ _ (pow_pos hW_pos d).ne'
    have hle1 : H_box d L A_D M pts (ρ_sph d) D ≤
        H_box d L (ContinuousLinearMap.id ℝ (Ed d)) M pts (ρ_sph d) (boxSet d z_ref W) +
        C17 * W ^ ((d : ℝ) - 1 / 20) := by
      have h1 := hcomp17 hN17 hx U k_L hW1 hW2 hL_lo hL_hi z_D z_ref eA.symm.toContinuousLinearMap
        (hz_D.trans (mul_le_mul_of_nonneg_right hc_str_le_box hR_pos.le))
        (by rw [hz_ref_c, norm_zero]; positivity) hdet_Ainv hAinv_sub
      have hcomp_id : A_D.comp eA.symm.toContinuousLinearMap = ContinuousLinearMap.id ℝ (Ed d) := by
        refine ContinuousLinearMap.ext fun v => ?_
        change A_D (eA.symm v) = v; rw [← heA]; exact eA.apply_symm_apply v
      change H_box d L A_D M pts (ρ_sph d) D ≤
          H_box d L (A_D.comp eA.symm.toContinuousLinearMap) M pts (ρ_sph d) (boxSet d z_ref W) +
            C17 * W ^ ((d : ℝ) - 1 / 20) at h1
      rwa [hcomp_id] at h1
    have hle2 : H_box d L (ContinuousLinearMap.id ℝ (Ed d)) M pts (ρ_sph d) (boxSet d z_ref W) ≤
        H_box d L A_D M pts (ρ_sph d) D + C17 * W ^ ((d : ℝ) - 1 / 20) := by
      have h2 := hcomp17 hN17 hx U k_L hW1 hW2 hL_lo hL_hi z_ref z_D A_D
        (by rw [hz_ref_c, norm_zero]; positivity)
        (hz_D.trans (mul_le_mul_of_nonneg_right hc_str_le_box hR_pos.le)) hdet_AD hA_D_8
      change H_box d L (chartDist d hd (R⁻¹ • boxCenter d z_ref W)) M pts (ρ_sph d) (boxSet d z_ref W) ≤
          H_box d L ((chartDist d hd (R⁻¹ • boxCenter d z_ref W)).comp A_D) M pts (ρ_sph d) D +
            C17 * W ^ ((d : ℝ) - 1 / 20) at h2
      rwa [hA_ref, ContinuousLinearMap.id_comp] at h2
    rw [hqW_eq, abs_le]; constructor <;> linarith
  -- Step 2: Traceless derivative bound via `stress_uniformity_traceless`!
  have htraceless : ∀ N_op : Ed d →L[ℝ] Ed d, ‖N_op‖ ≤ 1 →
      LinearMap.trace ℝ (Ed d) N_op.toLinearMap = 0 →
      |H_box_deriv d L A_D (N_op.comp A_D) M pts (ρ_sph d) D| ≤ C_tr0 * W ^ ((d : ℝ) - 1 / 40) :=
    fun N_op hN_op htr0 =>
      stress_uniformity_traceless hd hC17_pos hC_H_pos hC_tay_pos hsep k_L hR_pos hW1 hR64_ge1 hdW_le_R64 hCC
        (hz_D.trans (mul_le_mul_of_nonneg_right hc_str_le_box hR_pos.le)) hdom_D hA_D_32 hdet_AD
        (fun T hdetT hTsub => hcomp17 hN17 hx U k_L hW1 hW2 hL_lo hL_hi z_D z_D T
          (hz_D.trans (mul_le_mul_of_nonneg_right hc_str_le_box hR_pos.le))
          (hz_D.trans (mul_le_mul_of_nonneg_right hc_str_le_box hR_pos.le)) hdetT hTsub)
        (fun A hA => hC_H M pts hsep (R / 16) (R / 64) hR64_ge1 hCC z_D k_L A hW1 hdW_le_R64 hdom_D hA)
        (fun N' s hN' hs => hC_tay M pts hsep (R / 16) (R / 64) hR64_ge1 hCC z_D k_L A_D N' hW1 hdW_le_R64 hdom_D hA_D_8 hN' hs)
        N_op hN_op htr0
  -- Step 3: Split `M_op = 2 • N_op + c • id` (`tr N_op = 0`, `‖N_op‖ ≤ 1`, `c = tr M_op / d`) and combine!
  let trM : ℝ := LinearMap.trace ℝ (Ed d) M_op.toLinearMap
  let c : ℝ := trM / (d : ℝ)
  have hc_abs : |c| ≤ 1 := by
    dsimp [c, trM]
    rw [abs_div, abs_of_pos hd_pos, div_le_one hd_pos]
    exact (abs_trace_le_mul_norm M_op).trans (by nlinarith)
  let N_op : Ed d →L[ℝ] Ed d := (1 / 2 : ℝ) • (M_op - c • ContinuousLinearMap.id ℝ (Ed d))
  have hN_tr : LinearMap.trace ℝ (Ed d) N_op.toLinearMap = 0 := by
    change LinearMap.trace ℝ (Ed d) ((1 / 2 : ℝ) • (M_op.toLinearMap - c • (ContinuousLinearMap.id ℝ (Ed d)).toLinearMap)) = 0
    rw [map_smul, map_sub, map_smul, trace_id_Ed d]
    dsimp [c, trM]; field_simp [hd_pos.ne']; ring
  have hN_norm : ‖N_op‖ ≤ 1 := by
    dsimp [N_op]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsub : ‖M_op - c • ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 2 := by
      calc ‖M_op - c • ContinuousLinearMap.id ℝ (Ed d)‖
          ≤ ‖M_op‖ + ‖c • ContinuousLinearMap.id ℝ (Ed d)‖ := norm_sub_le _ _
        _ = ‖M_op‖ + |c| * ‖ContinuousLinearMap.id ℝ (Ed d)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 + 1 * 1 := add_le_add hM_op (mul_le_mul hc_abs ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    linarith
  have hM_decomp : M_op.comp A_D = (2 : ℝ) • (N_op.comp A_D) + c • A_D :=
    ContinuousLinearMap.ext fun v => by simp [N_op, smul_sub, sub_add_cancel]
  have hlin := H_box_deriv_linear_second hd hL_pos hA_D_4 (N_op.comp A_D) A_D 2 c pts (ρ_sph d) z_D hW_pos
  rw [← hM_decomp] at hlin
  -- Pure-trace error: `|H_box_deriv A_D A_D + (d - 1) * H_box A_D| ≤ 12800 * C_tr * W^(d - 1/40)`
  have htr_id := hC_tr M pts hsep (R / 16) (R / 64) hR64_ge1 hCC z_D A_D hL1 hLW hdW_le_R64 hdom_D hA_D_4
  have hL_inv_log : W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2 ≤ 12800 * W ^ ((d : ℝ) - 1 / 40) := by
    have hLinv : L⁻¹ ≤ 2 * W ^ (-(1 : ℝ) / 10) := by
      have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2) * W ^ ((1 : ℝ) / 10)) hL_lo
      rw [mul_inv, one_div, inv_inv, ← Real.rpow_neg hW_pos.le] at h1
      simpa [neg_div] using h1
    have hlog := log_sq_two_mul_le_rpow hW1
    have hpow : W ^ d * W ^ (-(1 : ℝ) / 10) * W ^ ((1 : ℝ) / 20) ≤ W ^ ((d : ℝ) - 1 / 40) := by
      rw [← Real.rpow_natCast W d, ← Real.rpow_add hW_pos, ← Real.rpow_add hW_pos]
      exact Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
    calc W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2
        ≤ W ^ d * (2 * W ^ (-(1 : ℝ) / 10)) * (6400 * W ^ ((1 : ℝ) / 20)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLinv (pow_nonneg hW_pos.le d)) hlog (sq_nonneg _) (by positivity)
      _ = 12800 * (W ^ d * W ^ (-(1 : ℝ) / 10) * W ^ ((1 : ℝ) / 20)) := by ring
      _ ≤ 12800 * W ^ ((d : ℝ) - 1 / 40) := mul_le_mul_of_nonneg_left hpow (by norm_num)
  have htr_err : |H_box_deriv d L A_D A_D M pts (ρ_sph d) D + ((d : ℝ) - 1) * H_box d L A_D M pts (ρ_sph d) D| ≤
      12800 * C_tr * W ^ ((d : ℝ) - 1 / 40) :=
    htr_id.trans (by
      calc C_tr * W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2
          = C_tr * (W ^ d * L⁻¹ * (Real.log (2 * W)) ^ 2) := by ring
        _ ≤ C_tr * (12800 * W ^ ((d : ℝ) - 1 / 40)) := mul_le_mul_of_nonneg_left hL_inv_log hC_tr_pos.le
        _ = 12800 * C_tr * W ^ ((d : ℝ) - 1 / 40) := by ring)
  have hW_20_40 : W ^ ((d : ℝ) - 1 / 20) ≤ W ^ ((d : ℝ) - 1 / 40) :=
    Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
  have htr_qW : |H_box_deriv d L A_D A_D M pts (ρ_sph d) D + ((d : ℝ) - 1) * q_W * W ^ d| ≤
      (12800 * C_tr + ((d : ℝ) - 1) * C17) * W ^ ((d : ℝ) - 1 / 40) := by
    have heq : H_box_deriv d L A_D A_D M pts (ρ_sph d) D + ((d : ℝ) - 1) * q_W * W ^ d =
        (H_box_deriv d L A_D A_D M pts (ρ_sph d) D + ((d : ℝ) - 1) * H_box d L A_D M pts (ρ_sph d) D) +
        (-(((d : ℝ) - 1) * (H_box d L A_D M pts (ρ_sph d) D - q_W * W ^ d))) := by ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hs_pos]
    have h2 := (mul_le_mul_of_nonneg_left (hH_unif.trans (mul_le_mul_of_nonneg_left hW_20_40 hC17_pos.le)) hs_pos.le)
    linarith
  have hN_bd := htraceless N_op hN_norm hN_tr
  have hfinal_eq : H_box_deriv d L A_D (M_op.comp A_D) M pts (ρ_sph d) D +
      (((d : ℝ) - 1) / (d : ℝ)) * q_W * W ^ d * trM =
      2 * H_box_deriv d L A_D (N_op.comp A_D) M pts (ρ_sph d) D +
      c * (H_box_deriv d L A_D A_D M pts (ρ_sph d) D + ((d : ℝ) - 1) * q_W * W ^ d) := by
    rw [hlin]; dsimp [c]; field_simp [hd_pos.ne']; ring
  rw [show LinearMap.trace ℝ (Ed d) M_op.toLinearMap = trM from rfl, hfinal_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
  have hterm2 : |c| * |H_box_deriv d L A_D A_D M pts (ρ_sph d) D + ((d : ℝ) - 1) * q_W * W ^ d| ≤
      (12800 * C_tr + ((d : ℝ) - 1) * C17) * W ^ ((d : ℝ) - 1 / 40) := by
    calc |c| * |H_box_deriv d L A_D A_D M pts (ρ_sph d) D + ((d : ℝ) - 1) * q_W * W ^ d|
        ≤ 1 * ((12800 * C_tr + ((d : ℝ) - 1) * C17) * W ^ ((d : ℝ) - 1 / 40)) :=
          mul_le_mul hc_abs htr_qW (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  dsimp [C18]; linarith

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.StressUniformity
