import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaChart
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.EqualAreaDiv
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ShortKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonianBase
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.TruncatedBivariate
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.ChartPullback
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernel
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxKernelAbs
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoxEnergy
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.StressUniformity
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase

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
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.FirstVariation
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.StressUniformity
open Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgBase

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgLocal

/-! ### Section 3: Local Box Linearization (`box_linearization_bound`) -/

/-- Adjoint identity `inner (tanFrame u0 a) b = inner a (tanFrameAdj u0 b)`. -/
private lemma tanFrame_inner_eq (d : ℕ) (hd : 2 ≤ d) (U : E d ≃ₗᵢ[ℝ] E d)
    {u0 : Ed d} (hu0 : ‖u0‖ < 1 / 4) (a : Ed d) (b : E d) :
    inner ℝ (tanFrame d hd U u0 hu0 a) b = inner ℝ a (tanFrameAdj d hd U u0 b) := by
  have hy := eaChart0_mem_ball_half d hd hu0
  let H := householderIso (e0 d) hy
  have h1 : inner ℝ (U (H (negStdEmbed d a))) b = inner ℝ (H (negStdEmbed d a)) (U.symm b) := by
    have := U.inner_map_map (H (negStdEmbed d a)) (U.symm b)
    rwa [U.apply_symm_apply] at this
  have h2 : inner ℝ (H (negStdEmbed d a)) (U.symm b) =
      inner ℝ (negStdEmbed d a) (householderCLM (e0 d) (eaChart0 d hd u0) (U.symm b)) := by
    have hinv : H (householderCLM (e0 d) (eaChart0 d hd u0) (U.symm b)) = U.symm b := by
      rw [householderIso_apply, householderCLM_invol (e0 d) hy]
    have := H.inner_map_map (negStdEmbed d a) (householderCLM (e0 d) (eaChart0 d hd u0) (U.symm b))
    rwa [hinv] at this
  have h3 : ∀ z : Amb d, inner ℝ (negStdEmbed d a) z = inner ℝ a (-(stdProj d z)) := fun z => by
    have hemb : negStdEmbed d a = -(stdEmbed d a) := rfl
    rw [hemb, inner_neg_left, inner_neg_right]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_succ]
    have h0 : (stdEmbed d a).ofLp 0 = 0 := rfl
    rw [h0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  exact h1.trans (h2.trans (h3 _))

/-- Trace of `fderiv ℝ w z` equals `EqualAreaDiv.eucDiv d w z`. -/
private lemma trace_fderiv_eq_eucDiv (d : ℕ) (w : Ed d → Ed d) (z : Ed d) :
    LinearMap.trace ℝ (Ed d) (fderiv ℝ w z).toLinearMap = EqualAreaDiv.eucDiv d w z := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  unfold EqualAreaDiv.eucDiv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hbi : b i = EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [hbi]
  rfl

private lemma eaUnit_fderiv2_lip_apply (d : ℕ) (hd : 2 ≤ d)
    (U : E d ≃ₗᵢ[ℝ] E d) {C3 : ℝ} (hC3_pos : 0 < C3)
    (hC3 : ∀ (U : E d ≃ₗᵢ[ℝ] E d) (q : Ed d), q ∈ Metric.closedBall 0 (1 / 2) → ‖iteratedFDeriv ℝ 3 (eaUnit d hd U) q‖ ≤ C3)
    {p q : Ed d} (hp : p ∈ Metric.closedBall (0 : Ed d) (1 / 2)) (hq : q ∈ Metric.closedBall (0 : Ed d) (1 / 2))
    (v0 h : Ed d) :
    ‖(fderiv ℝ (fderiv ℝ (eaUnit d hd U)) p - fderiv ℝ (fderiv ℝ (eaUnit d hd U)) q) h v0‖ ≤
      C3 * ‖p - q‖ * ‖h‖ * ‖v0‖ := by
  have hcb_ball : Metric.closedBall (0 : Ed d) (1 / 2) ⊆ Metric.ball (0 : Ed d) (3 / 4) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hcd3 : ContDiffOn ℝ 3 (eaUnit d hd U) (Metric.ball 0 (3 / 4)) :=
    (eaUnit_contDiffOn d hd U).of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have hcd2_f1 : ContDiffOn ℝ 2 (fderiv ℝ (eaUnit d hd U)) (Metric.ball 0 (3 / 4)) :=
    hcd3.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  let ev : (Ed d →L[ℝ] E d) →L[ℝ] E d := ContinuousLinearMap.apply ℝ (E d) v0
  let gv : Ed d → E d := fun x => ev (fderiv ℝ (eaUnit d hd U) x)
  have hgv_cd2 : ContDiffOn ℝ 2 gv (Metric.ball 0 (3 / 4)) := ev.contDiff.comp_contDiffOn hcd2_f1
  have hgv_fd : ∀ x ∈ Metric.ball (0 : Ed d) (3 / 4),
      fderiv ℝ gv x = ev.comp (fderiv ℝ (fderiv ℝ (eaUnit d hd U)) x) := fun x hx => by
    have hd_x : DifferentiableAt ℝ (fderiv ℝ (eaUnit d hd U)) x :=
      (hcd2_f1.differentiableOn (WithTop.coe_ne_zero.mpr (by norm_num)) x hx).differentiableAt
        (Metric.isOpen_ball.mem_nhds hx)
    have hfeq : gv = (⇑ev) ∘ fderiv ℝ (eaUnit d hd U) := rfl
    rw [hfeq]
    exact (ev.hasFDerivAt.comp x hd_x.hasFDerivAt).fderiv
  have hgv_d2_bd : ∀ x ∈ Metric.closedBall (0 : Ed d) (1 / 2), ‖fderiv ℝ (fderiv ℝ gv) x‖ ≤ C3 * ‖v0‖ := fun x hx => by
    have hx_b : x ∈ Metric.ball (0 : Ed d) (3 / 4) := hcb_ball hx
    have heq1 : ‖iteratedFDeriv ℝ 2 gv x‖ = ‖fderiv ℝ (fderiv ℝ gv) x‖ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [← heq1]
    have hfeq : gv = (⇑ev) ∘ fderiv ℝ (eaUnit d hd U) := rfl
    rw [hfeq, ev.iteratedFDeriv_comp_left (hcd2_f1.contDiffAt (Metric.isOpen_ball.mem_nhds hx_b)) le_rfl]
    have h1 := ev.norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ 2 (fderiv ℝ (eaUnit d hd U)) x)
    have h2 : ‖iteratedFDeriv ℝ 2 (fderiv ℝ (eaUnit d hd U)) x‖ = ‖iteratedFDeriv ℝ 3 (eaUnit d hd U) x‖ :=
      norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2)
    have hev : ‖ev‖ ≤ ‖v0‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v0) fun L => by
      simpa only [ev, ContinuousLinearMap.apply_apply, mul_comm] using L.le_opNorm v0
    calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 (fderiv ℝ (eaUnit d hd U)) x)‖
        ≤ ‖ev‖ * ‖iteratedFDeriv ℝ 2 (fderiv ℝ (eaUnit d hd U)) x‖ := h1
      _ ≤ ‖v0‖ * C3 := mul_le_mul hev (by rw [h2]; exact hC3 U x hx) (norm_nonneg _) (norm_nonneg v0)
      _ = C3 * ‖v0‖ := mul_comm _ _
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => ((hgv_cd2.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).differentiableOn one_ne_zero x
      (hcb_ball hx)).differentiableAt (Metric.isOpen_ball.mem_nhds (hcb_ball hx)))
    hgv_d2_bd (convex_closedBall (0 : Ed d) (1 / 2)) hq hp
  have hsub_apply : (fderiv ℝ (fderiv ℝ (eaUnit d hd U)) p - fderiv ℝ (fderiv ℝ (eaUnit d hd U)) q) h v0 =
      (fderiv ℝ gv p - fderiv ℝ gv q) h := by
    rw [hgv_fd p (hcb_ball hp), hgv_fd q (hcb_ball hq)]
    rfl
  rw [hsub_apply]
  have hC3v0 : 0 ≤ C3 * ‖v0‖ := mul_nonneg hC3_pos.le (norm_nonneg v0)
  calc ‖(fderiv ℝ gv p - fderiv ℝ gv q) h‖
      ≤ ‖fderiv ℝ gv p - fderiv ℝ gv q‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (C3 * ‖v0‖ * ‖p - q‖) * ‖h‖ := mul_le_mul_of_nonneg_right hmvt (norm_nonneg h)
    _ = C3 * ‖p - q‖ * ‖h‖ * ‖v0‖ := by ring

/-- Algebraic construction of `M_D` and `L0` at the box center `zc = boxCenter d z0 W`,
satisfying `trace M_D = EqualAreaDiv.eucDiv d w zc`, `‖M_D‖ ≤ C_M * B`,
`tanFrameAdj u0 (L0 h) = (M_D.comp A_D) h`, and `‖L0 h‖ ≤ (C1 + C2) * B * ‖h‖`. -/
private lemma push_vec_linear_part (d : ℕ) (hd : 2 ≤ d)
    (U : E d ≃ₗᵢ[ℝ] E d) {C1 C2 R W T B : ℝ}
    (hC1_pos : 0 < C1) (hC2_pos : 0 < C2)
    (hC1 : ∀ (U : E d ≃ₗᵢ[ℝ] E d) (q : Ed d), q ∈ Metric.closedBall 0 (1 / 2) → ‖iteratedFDeriv ℝ 1 (eaUnit d hd U) q‖ ≤ C1)
    (hC2 : ∀ (U : E d ≃ₗᵢ[ℝ] E d) (q : Ed d), q ∈ Metric.closedBall 0 (1 / 2) → ‖iteratedFDeriv ℝ 2 (eaUnit d hd U) q‖ ≤ C2)
    (hR1 : 1 ≤ R) (hTR : T ≤ R / 16) (hB : 0 ≤ B)
    (z0 : Ed d)
    (hu0 : ‖R⁻¹ • boxCenter d z0 W‖ ≤ 1 / 8)
    (hA16 : ‖chartDist d hd (R⁻¹ • boxCenter d z0 W) - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 16)
    {w : Ed d → Ed d} (hw0 : ∀ u : Ed d, ‖w u‖ ≤ B * T) (hw1 : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) :
    let zc := boxCenter d z0 W
    let u0 := R⁻¹ • zc
    let A_D := chartDist d hd u0
    let L0 : Ed d →L[ℝ] E d :=
      (fderiv ℝ (eaUnit d hd U) u0).comp (fderiv ℝ w zc) +
        R⁻¹ • ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0).flip (w zc))
    ∃ M_D : Ed d →L[ℝ] Ed d,
      LinearMap.trace ℝ (Ed d) M_D.toLinearMap = EqualAreaDiv.eucDiv d w zc ∧
      ‖M_D‖ ≤ 2 * (2 + C2) * B ∧
      (∀ h : Ed d, tanFrameAdj d hd U u0 (L0 h) = (M_D.comp A_D) h) ∧
      (∀ h : Ed d, ‖L0 h‖ ≤ (C1 + C2) * B * ‖h‖) := by
  let zc : Ed d := boxCenter d z0 W
  let u0 : Ed d := R⁻¹ • zc
  let A_D : Ed d →L[ℝ] Ed d := chartDist d hd u0
  let L0 : Ed d →L[ℝ] E d :=
    (fderiv ℝ (eaUnit d hd U) u0).comp (fderiv ℝ w zc) +
      R⁻¹ • ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0).flip (w zc))
  have hR_pos : 0 < R := by linarith only [hR1]
  have hu0_4 : ‖u0‖ < 1 / 4 := by linarith only [hu0]
  have hy := eaChart0_mem_ball_half d hd hu0_4
  obtain ⟨eA, heA, heA_inv, _⟩ :=
    clm_equiv_of_norm_sub_id_le (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num) hA16
  have heA_inv_le : ‖eA.symm.toContinuousLinearMap‖ ≤ 2 := heA_inv.trans (by norm_num)
  have hA_op : ‖A_D‖ ≤ 2 := by
    have h1 := norm_add_le (A_D - ContinuousLinearMap.id ℝ (Ed d)) (ContinuousLinearMap.id ℝ (Ed d))
    simp only [sub_add_cancel] at h1
    linarith [h1, hA16, ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Ed d)]
  let P_tan : Amb d →L[ℝ] Ed d := (-(stdProj d)).comp (householderCLM (e0 d) (eaChart0 d hd u0))
  let Curv_D : Ed d →L[ℝ] Ed d := P_tan.comp (fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0 (w zc))
  let M_D : Ed d →L[ℝ] Ed d := (A_D.comp (fderiv ℝ w zc) + R⁻¹ • Curv_D).comp eA.symm.toContinuousLinearMap
  have hPtan_norm : ‖P_tan‖ ≤ 1 := by
    have hH_op : ‖householderCLM (e0 d) (eaChart0 d hd u0)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul, ← householderIso_apply (e0 d) hy v, (householderIso (e0 d) hy).norm_map]
    calc ‖(-(stdProj d)).comp (householderCLM (e0 d) (eaChart0 d hd u0))‖
        ≤ ‖-(stdProj d)‖ * ‖householderCLM (e0 d) (eaChart0 d hd u0)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := by rw [norm_neg]; exact mul_le_mul (norm_stdProj_le_one d) hH_op (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hu0_ball : u0 ∈ Metric.ball (0 : Ed d) (3 / 4) := by rw [Metric.mem_ball, dist_zero_right]; linarith only [hu0]
  have hf_eaUnit : ∀ z ∈ Metric.ball (0 : Ed d) (3 / 4),
      fderiv ℝ (eaUnit d hd U) z = U.toContinuousLinearMap.comp (fderiv ℝ (eaChart0 d hd) z) := fun z hz => by
    have hda : DifferentiableAt ℝ (eaChart0 d hd) z :=
      ((eaChart0_contDiffOn d hd).differentiableOn (WithTop.coe_ne_zero.mpr (by decide)) z hz).differentiableAt
        (Metric.isOpen_ball.mem_nhds hz)
    exact (U.toContinuousLinearMap.hasFDerivAt.comp z hda.hasFDerivAt).fderiv
  have hf2_eaUnit : ∀ (ξ η : Ed d),
      fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0 ξ η = U (fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0 ξ η) := fun ξ η => by
    have hev : fderiv ℝ (eaUnit d hd U) =ᶠ[𝓝 u0] fun z => U.toContinuousLinearMap.comp (fderiv ℝ (eaChart0 d hd) z) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu0_ball) hf_eaUnit
    rw [hev.fderiv_eq]
    let compU : (Ed d →L[ℝ] Amb d) →L[ℝ] (Ed d →L[ℝ] E d) :=
      ContinuousLinearMap.compL ℝ (Ed d) (Amb d) (E d) U.toContinuousLinearMap
    have hcd2 : ContDiffOn ℝ 2 (eaChart0 d hd) (Metric.ball 0 (3 / 4)) :=
      (eaChart0_contDiffOn d hd).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hda2 : DifferentiableAt ℝ (fderiv ℝ (eaChart0 d hd)) u0 :=
      ((hcd2.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).differentiableOn one_ne_zero u0 hu0_ball).differentiableAt
        (Metric.isOpen_ball.mem_nhds hu0_ball)
    have hcomp := (compU.hasFDerivAt.comp u0 hda2.hasFDerivAt).fderiv
    have hfeq : (fun z => compU (fderiv ℝ (eaChart0 d hd) z)) = (⇑compU) ∘ fderiv ℝ (eaChart0 d hd) := rfl
    change fderiv ℝ (fun z => compU (fderiv ℝ (eaChart0 d hd) z)) u0 ξ η = _
    rw [hfeq, hcomp]
    rfl
  have hM_trace : LinearMap.trace ℝ (Ed d) M_D.toLinearMap = EqualAreaDiv.eucDiv d w zc := by
    have hsplit : M_D.toLinearMap =
        ((eA.toLinearEquiv.toLinearMap.comp (fderiv ℝ w zc).toLinearMap).comp eA.symm.toLinearEquiv.toLinearMap) +
        R⁻¹ • (Curv_D.comp eA.symm.toContinuousLinearMap).toLinearMap := by
      apply LinearMap.ext; intro v
      have hAe : A_D = eA.toContinuousLinearMap := heA.symm
      change M_D v = _
      dsimp only [M_D]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        ContinuousLinearMap.coe_coe, hAe]
      rfl
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    have htr1 : LinearMap.trace ℝ (Ed d)
        ((eA.toLinearEquiv.toLinearMap.comp (fderiv ℝ w zc).toLinearMap).comp eA.symm.toLinearEquiv.toLinearMap) =
        EqualAreaDiv.eucDiv d w zc := by
      have hc := LinearMap.trace_conj' (fderiv ℝ w zc).toLinearMap eA.toLinearEquiv
      have hconj : eA.toLinearEquiv.conj (fderiv ℝ w zc).toLinearMap =
          (eA.toLinearEquiv.toLinearMap.comp (fderiv ℝ w zc).toLinearMap).comp eA.symm.toLinearEquiv.toLinearMap := rfl
      rw [← hconj, hc, trace_fderiv_eq_eucDiv]
    have htr2 : LinearMap.trace ℝ (Ed d) (Curv_D.comp eA.symm.toContinuousLinearMap).toLinearMap = 0 :=
      chartDist_deriv_trace_zero d hd hu0_4 eA heA (w zc)
    rw [htr1, htr2, mul_zero, add_zero]
  have hCurv_norm : ‖Curv_D‖ ≤ C2 * (B * T) := by
    have h2_ea : ‖fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0‖ ≤ C2 := by
      have h2u : ‖iteratedFDeriv ℝ 2 (eaUnit d hd U) u0‖ ≤ C2 :=
        hC2 U u0 (by rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hu0])
      have heq1 : ‖iteratedFDeriv ℝ 2 (eaUnit d hd U) u0‖ = ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0‖ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
      have heq2 : ‖fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0‖ = ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0‖ := by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0)) fun ξ => ?_
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
          rw [← U.norm_map, ← hf2_eaUnit ξ η]
          exact ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0 ξ).le_opNorm η).trans
            (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0).le_opNorm ξ) (norm_nonneg η))
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0)) fun ξ => ?_
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
          rw [hf2_eaUnit ξ η, U.norm_map]
          exact ((fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0 ξ).le_opNorm η).trans
            (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0).le_opNorm ξ) (norm_nonneg η))
      rw [heq2, ← heq1]; exact h2u
    calc ‖Curv_D‖ ≤ ‖P_tan‖ * ‖fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0 (w zc)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0‖ * ‖w zc‖) :=
          mul_le_mul hPtan_norm ((fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0).le_opNorm _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (C2 * (B * T)) := mul_le_mul_of_nonneg_left (mul_le_mul h2_ea (hw0 zc) (norm_nonneg _) hC2_pos.le) zero_le_one
      _ = C2 * (B * T) := one_mul _
  have hTR1 : T / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith only [hTR, hR_pos])
  have hM_norm : ‖M_D‖ ≤ 2 * (2 + C2) * B := by
    have hterm1 : ‖A_D.comp (fderiv ℝ w zc)‖ ≤ 2 * B :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hA_op (hw1 zc) (norm_nonneg _) zero_le_two)
    have hterm2 : ‖R⁻¹ • Curv_D‖ ≤ C2 * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      calc R⁻¹ * ‖Curv_D‖ ≤ R⁻¹ * (C2 * (B * T)) := mul_le_mul_of_nonneg_left hCurv_norm (inv_nonneg.mpr hR_pos.le)
        _ = (C2 * B) * (T / R) := by ring
        _ ≤ (C2 * B) * 1 := mul_le_mul_of_nonneg_left hTR1 (by positivity)
        _ = C2 * B := mul_one _
    calc ‖M_D‖ ≤ ‖A_D.comp (fderiv ℝ w zc) + R⁻¹ • Curv_D‖ * ‖eA.symm.toContinuousLinearMap‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖A_D.comp (fderiv ℝ w zc)‖ + ‖R⁻¹ • Curv_D‖) * 2 :=
          mul_le_mul (norm_add_le _ _) heA_inv_le (norm_nonneg _) (by positivity)
      _ ≤ (2 * B + C2 * B) * 2 := mul_le_mul_of_nonneg_right (by linarith only [hterm1, hterm2]) zero_le_two
      _ = 2 * (2 + C2) * B := by ring
  have hL0_proj : ∀ h : Ed d, tanFrameAdj d hd U u0 (L0 h) = (M_D.comp A_D) h := fun h => by
    have hAe : A_D = eA.toContinuousLinearMap := heA.symm
    have hMA : (M_D.comp A_D) h = A_D (fderiv ℝ w zc h) + R⁻¹ • Curv_D h := by
      dsimp only [M_D]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply]
      have hinv : eA.symm.toContinuousLinearMap (A_D h) = h := by rw [hAe]; exact eA.symm_apply_apply h
      rw [hinv]
    rw [hMA]
    have hsymm : fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0 h (w zc) = fderiv ℝ (fderiv ℝ (eaChart0 d hd)) u0 (w zc) h := by
      have hcd2 : ContDiffAt ℝ 2 (eaChart0 d hd) u0 :=
        ((eaChart0_contDiffOn d hd).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
          (Metric.isOpen_ball.mem_nhds hu0_ball)
      exact hcd2.isSymmSndFDerivAt (by simp) h (w zc)
    have hU_cancel : ∀ x : Amb d, U.symm.toContinuousLinearMap (U x) = x := fun x => U.symm_apply_apply x
    have hf_apply : ∀ ξ : Ed d,
        U.symm.toContinuousLinearMap (fderiv ℝ (eaUnit d hd U) u0 ξ) =
          fderiv ℝ (eaChart0 d hd) u0 ξ := fun ξ => by
      rw [hf_eaUnit u0 hu0_ball]
      exact U.symm_apply_apply _
    dsimp only [L0, tanFrameAdj, A_D, chartDist, Curv_D, P_tan]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.flip_apply,
      map_add, map_smul, hf_apply, hf2_eaUnit, hU_cancel, hsymm]
  have hu0_cb : u0 ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hu0]
  have h1_u0 : ‖fderiv ℝ (eaUnit d hd U) u0‖ ≤ C1 := by
    have h := hC1 U u0 hu0_cb; rwa [norm_iteratedFDeriv_one] at h
  have h2_u0 : ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0‖ ≤ C2 := by
    have h := hC2 U u0 hu0_cb
    have heq : ‖iteratedFDeriv ℝ 2 (eaUnit d hd U) u0‖ = ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0‖ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rwa [heq] at h
  have hL0_norm : ∀ h : Ed d, ‖L0 h‖ ≤ (C1 + C2) * B * ‖h‖ := fun h => by
    have ht1 : ‖fderiv ℝ (eaUnit d hd U) u0 (fderiv ℝ w zc h)‖ ≤ C1 * B * ‖h‖ :=
      ((fderiv ℝ (eaUnit d hd U) u0).le_opNorm _).trans
        ((mul_le_mul h1_u0 ((fderiv ℝ w zc).le_opNorm h) (norm_nonneg _) hC1_pos.le).trans
          (by have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw1 zc) (norm_nonneg h)) hC1_pos.le; linarith only [this]))
    have ht2 : ‖R⁻¹ • (fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0 h (w zc))‖ ≤ C2 * B * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      have h1 : ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0 h (w zc)‖ ≤ C2 * ‖h‖ * (B * T) :=
        ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0 h).le_opNorm _).trans
          (mul_le_mul (((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0).le_opNorm h).trans
            (mul_le_mul_of_nonneg_right h2_u0 (norm_nonneg h))) (hw0 zc) (norm_nonneg _) (by positivity))
      calc R⁻¹ * ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0 h (w zc)‖
          ≤ R⁻¹ * (C2 * ‖h‖ * (B * T)) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hR_pos.le)
        _ = (C2 * B * ‖h‖) * (T / R) := by ring
        _ ≤ (C2 * B * ‖h‖) * 1 := mul_le_mul_of_nonneg_left hTR1 (by positivity)
        _ = C2 * B * ‖h‖ := mul_one _
    have hsum : ‖L0 h‖ ≤ C1 * B * ‖h‖ + C2 * B * ‖h‖ := by
      dsimp only [L0]
      simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.flip_apply]
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    exact hsum.trans_eq (by ring)
  exact ⟨M_D, hM_trace, hM_norm, hL0_proj, hL0_norm⟩

/-- MVT Taylor remainder bound for `ψ(z) = fderiv (eaMicro U R) z (w z)` against `L0`. -/
private lemma push_vec_taylor_part (d : ℕ) (hd : 2 ≤ d)
    (U : E d ≃ₗᵢ[ℝ] E d) {C1 C2 C3 R W T B : ℝ}
    (hC1_pos : 0 < C1) (hC2_pos : 0 < C2) (hC3_pos : 0 < C3)
    (hC1 : ∀ (U : E d ≃ₗᵢ[ℝ] E d) (q : Ed d), q ∈ Metric.closedBall 0 (1 / 2) → ‖iteratedFDeriv ℝ 1 (eaUnit d hd U) q‖ ≤ C1)
    (hC2 : ∀ (U : E d ≃ₗᵢ[ℝ] E d) (q : Ed d), q ∈ Metric.closedBall 0 (1 / 2) → ‖iteratedFDeriv ℝ 2 (eaUnit d hd U) q‖ ≤ C2)
    (hC3 : ∀ (U : E d ≃ₗᵢ[ℝ] E d) (q : Ed d), q ∈ Metric.closedBall 0 (1 / 2) → ‖iteratedFDeriv ℝ 3 (eaUnit d hd U) q‖ ≤ C3)
    (hR1 : 1 ≤ R) (hW1 : 1 ≤ W) (hWT : W ≤ T) (hTR : T ≤ R / 16) (h2dW : 2 * ((d : ℝ) * W) ≤ R / 8) (hB : 0 ≤ B)
    (z0 : Ed d) (hu0 : ‖R⁻¹ • boxCenter d z0 W‖ ≤ 1 / 8)
    {w : Ed d → Ed d} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw0 : ∀ u : Ed d, ‖w u‖ ≤ B * T) (hw1 : ∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B)
    (hw2 : ∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) :
    let zc := boxCenter d z0 W
    let u0 := R⁻¹ • zc
    let L0 : Ed d →L[ℝ] E d :=
      (fderiv ℝ (eaUnit d hd U) u0).comp (fderiv ℝ w zc) +
        R⁻¹ • ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0).flip (w zc))
    ∀ u ∈ boxSet d z0 W, ∀ v ∈ boxSet d z0 W,
      ‖(fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)) - L0 (u - v)‖ ≤
        (2 * (d : ℝ) * (C1 + C2 + C3)) * B * (W / T) * ‖u - v‖ := by
  let zc : Ed d := boxCenter d z0 W
  let u0 : Ed d := R⁻¹ • zc
  let L0 : Ed d →L[ℝ] E d :=
    (fderiv ℝ (eaUnit d hd U) u0).comp (fderiv ℝ w zc) +
      R⁻¹ • ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0).flip (w zc))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hR_pos : 0 < R := by linarith only [hR1]
  have hW_pos : 0 < W := by linarith only [hW1]
  have hT_pos : 0 < T := by linarith only [hW1, hWT]
  have hu0_cb : u0 ∈ Metric.closedBall (0 : Ed d) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith only [hu0]
  have h1_u0 : ‖fderiv ℝ (eaUnit d hd U) u0‖ ≤ C1 := by
    have h := hC1 U u0 hu0_cb; rwa [norm_iteratedFDeriv_one] at h
  have h2_bd : ∀ q ∈ Metric.closedBall (0 : Ed d) (1 / 2), ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) q‖ ≤ C2 := fun q hq => by
    have h := hC2 U q hq
    have heq : ‖iteratedFDeriv ℝ 2 (eaUnit d hd U) q‖ = ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) q‖ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rwa [heq] at h
  let B_zc : Set (Ed d) := Metric.closedBall zc ((d : ℝ) * W)
  let φ : Ed d → E d := fun z => fderiv ℝ (eaUnit d hd U) (R⁻¹ • z) (w z)
  have hB_in_half : ∀ z ∈ B_zc, ‖R⁻¹ • z‖ ≤ 1 / 2 ∧ ‖z‖ < 3 / 4 * R := fun z hz => by
    have hz_zc : ‖z - zc‖ ≤ (d : ℝ) * W := by simpa [B_zc, Metric.mem_closedBall, dist_eq_norm] using hz
    have hzc_le : ‖zc‖ ≤ R / 8 := by
      have hEq : zc = R • u0 := (smul_inv_smul₀ hR_pos.ne' zc).symm
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
      calc R * ‖u0‖ ≤ R * (1 / 8) := mul_le_mul_of_nonneg_left hu0 hR_pos.le
        _ = R / 8 := by ring
    have hz_le : ‖z‖ ≤ R / 4 := by
      have htri := norm_add_le (z - zc) zc; rw [sub_add_cancel] at htri
      linarith only [htri, hz_zc, hzc_le, h2dW, hR_pos]
    refine ⟨?_, by linarith only [hz_le, hR_pos]⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    calc R⁻¹ * ‖z‖ ≤ R⁻¹ * (R / 4) := mul_le_mul_of_nonneg_left hz_le (inv_nonneg.mpr hR_pos.le)
      _ = 1 / 4 := by field_simp [hR_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hcd3 : ContDiffOn ℝ 3 (eaUnit d hd U) (Metric.ball 0 (3 / 4)) :=
    (eaUnit_contDiffOn d hd U).of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have hcd2_f1 : ContDiffOn ℝ 2 (fderiv ℝ (eaUnit d hd U)) (Metric.ball 0 (3 / 4)) :=
    hcd3.fderiv_of_isOpen Metric.isOpen_ball (by norm_num)
  have hcb_ball : Metric.closedBall (0 : Ed d) (1 / 2) ⊆ Metric.ball (0 : Ed d) (3 / 4) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hφ_fderiv : ∀ z ∈ B_zc, HasFDerivAt φ
      ((fderiv ℝ (eaUnit d hd U) (R⁻¹ • z)).comp (fderiv ℝ w z) +
        R⁻¹ • ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (R⁻¹ • z)).flip (w z))) z := fun z hz => by
    have hz_ball : R⁻¹ • z ∈ Metric.ball (0 : Ed d) (3 / 4) :=
      hcb_ball (by simpa [Metric.mem_closedBall, dist_zero_right] using (hB_in_half z hz).1)
    have hdf1 : HasFDerivAt (fun x : Ed d => fderiv ℝ (eaUnit d hd U) (R⁻¹ • x))
        ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (R⁻¹ • z)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Ed d))) z := by
      have hd_at : DifferentiableAt ℝ (fderiv ℝ (eaUnit d hd U)) (R⁻¹ • z) :=
        (hcd2_f1.differentiableOn (WithTop.coe_ne_zero.mpr (by norm_num)) _ hz_ball).differentiableAt
          (Metric.isOpen_ball.mem_nhds hz_ball)
      exact hd_at.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul R⁻¹)
    have hdw : HasFDerivAt w (fderiv ℝ w z) z :=
      ((hw.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero z).hasFDerivAt
    have hclm := hdf1.clm_apply hdw
    refine hclm.congr_fderiv ?_
    ext h; simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  have hφ_diff_bd : ∀ z ∈ B_zc,
      ‖((fderiv ℝ (eaUnit d hd U) (R⁻¹ • z)).comp (fderiv ℝ w z) +
          R⁻¹ • ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (R⁻¹ • z)).flip (w z))) - L0‖ ≤
        (2 * (d : ℝ) * (C1 + C2 + C3)) * B * (W / T) := fun z hz => by
    have hz_zc : ‖z - zc‖ ≤ (d : ℝ) * W := by simpa [B_zc, Metric.mem_closedBall, dist_eq_norm] using hz
    have hsm_dist : ‖R⁻¹ • z - u0‖ ≤ (d : ℝ) * W / R := by
      have h1 : R⁻¹ • z - u0 = R⁻¹ • (z - zc) := by dsimp only [u0]; rw [smul_sub]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hz_zc hR_pos.le
    have hf1_lip : ‖fderiv ℝ (eaUnit d hd U) (R⁻¹ • z) - fderiv ℝ (eaUnit d hd U) u0‖ ≤ C2 * ((d : ℝ) * W / R) := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun q hq => (hcd2_f1.differentiableOn (WithTop.coe_ne_zero.mpr (by norm_num)) q (hcb_ball hq)).differentiableAt (Metric.isOpen_ball.mem_nhds (hcb_ball hq)))
        (fun q hq => h2_bd q hq) (convex_closedBall (0 : Ed d) (1 / 2)) hu0_cb
        (by simpa [Metric.mem_closedBall, dist_zero_right] using (hB_in_half z hz).1)
      exact hmvt.trans (mul_le_mul_of_nonneg_left hsm_dist hC2_pos.le)
    have hf2_lip_apply : ∀ (v0 h : Ed d),
        ‖(fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (R⁻¹ • z) - fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0) h v0‖ ≤
          C3 * ((d : ℝ) * W / R) * ‖h‖ * ‖v0‖ := fun v0 h => by
      have h1 := eaUnit_fderiv2_lip_apply d hd U hC3_pos hC3
        (by simpa [Metric.mem_closedBall, dist_zero_right] using (hB_in_half z hz).1) hu0_cb v0 h
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm_dist hC3_pos.le) (norm_nonneg h)) (norm_nonneg v0))
    have hw_lip : ‖w z - w zc‖ ≤ B * ((d : ℝ) * W) := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun q _ => (hw.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).differentiable one_ne_zero q)
        (fun q _ => hw1 q) convex_univ (mem_univ zc) (mem_univ z)
      exact hmvt.trans (mul_le_mul_of_nonneg_left hz_zc hB)
    have hw1_lip : ‖fderiv ℝ w z - fderiv ℝ w zc‖ ≤ (B / T) * ((d : ℝ) * W) := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun q _ => ((hw.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).fderiv_right (by norm_num)).differentiable one_ne_zero q)
        (fun q _ => by
          have heq : ‖iteratedFDeriv ℝ 2 w q‖ = ‖fderiv ℝ (fderiv ℝ w) q‖ := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
          rw [← heq]; exact hw2 q)
        convex_univ (mem_univ zc) (mem_univ z)
      exact hmvt.trans (mul_le_mul_of_nonneg_left hz_zc (by positivity))
    have hWR_le_WT : W / R ≤ W / T := div_le_div_of_nonneg_left hW_pos.le hT_pos (by linarith only [hTR, hR_pos])
    have hTR1 : T / R ≤ 1 := (div_le_one hR_pos).mpr (by linarith only [hTR, hR_pos])
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    have hsplit : (((fderiv ℝ (eaUnit d hd U) (R⁻¹ • z)).comp (fderiv ℝ w z) +
          R⁻¹ • ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (R⁻¹ • z)).flip (w z))) - L0) h =
        (fderiv ℝ (eaUnit d hd U) (R⁻¹ • z) - fderiv ℝ (eaUnit d hd U) u0) (fderiv ℝ w z h) +
        fderiv ℝ (eaUnit d hd U) u0 ((fderiv ℝ w z - fderiv ℝ w zc) h) +
        R⁻¹ • ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (R⁻¹ • z) - fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0) h (w z)) +
        R⁻¹ • (fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0 h (w z - w zc)) := by
      dsimp only [L0]
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearMap.flip_apply, map_sub, smul_sub]
      abel
    rw [hsplit]
    have ha : ‖(fderiv ℝ (eaUnit d hd U) (R⁻¹ • z) - fderiv ℝ (eaUnit d hd U) u0) (fderiv ℝ w z h)‖ ≤
        ((d : ℝ) * C2 * B * (W / T)) * ‖h‖ := by
      calc _ ≤ ‖fderiv ℝ (eaUnit d hd U) (R⁻¹ • z) - fderiv ℝ (eaUnit d hd U) u0‖ * ‖fderiv ℝ w z h‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C2 * ((d : ℝ) * W / R)) * (B * ‖h‖) :=
            mul_le_mul hf1_lip (((fderiv ℝ w z).le_opNorm h).trans (mul_le_mul_of_nonneg_right (hw1 z) (norm_nonneg h)))
              (norm_nonneg _) (by positivity)
        _ = ((d : ℝ) * C2 * B * (W / R)) * ‖h‖ := by ring
        _ ≤ ((d : ℝ) * C2 * B * (W / T)) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWR_le_WT (by positivity)) (norm_nonneg h)
    have hb : ‖fderiv ℝ (eaUnit d hd U) u0 ((fderiv ℝ w z - fderiv ℝ w zc) h)‖ ≤
        ((d : ℝ) * C1 * B * (W / T)) * ‖h‖ := by
      calc _ ≤ ‖fderiv ℝ (eaUnit d hd U) u0‖ * ‖(fderiv ℝ w z - fderiv ℝ w zc) h‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ C1 * (((B / T) * ((d : ℝ) * W)) * ‖h‖) :=
            mul_le_mul h1_u0 (((fderiv ℝ w z - fderiv ℝ w zc).le_opNorm h).trans
              (mul_le_mul_of_nonneg_right hw1_lip (norm_nonneg h))) (norm_nonneg _) hC1_pos.le
        _ = ((d : ℝ) * C1 * B * (W / T)) * ‖h‖ := by ring
    have hc : ‖R⁻¹ • ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (R⁻¹ • z) - fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0) h (w z))‖ ≤
        ((d : ℝ) * C3 * B * (W / T)) * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      have hinner : ‖(fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (R⁻¹ • z) - fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0) h (w z)‖ ≤
          (C3 * ((d : ℝ) * W / R) * ‖h‖) * (B * T) :=
        (hf2_lip_apply (w z) h).trans (mul_le_mul_of_nonneg_left (hw0 z) (by positivity))
      calc R⁻¹ * ‖(fderiv ℝ (fderiv ℝ (eaUnit d hd U)) (R⁻¹ • z) - fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0) h (w z)‖
          ≤ R⁻¹ * ((C3 * ((d : ℝ) * W / R) * ‖h‖) * (B * T)) := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hR_pos.le)
        _ = ((d : ℝ) * C3 * B * (W / R) * (T / R)) * ‖h‖ := by ring
        _ ≤ ((d : ℝ) * C3 * B * (W / T) * 1) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hWR_le_WT (by positivity)) hTR1 (by positivity) (by positivity)) (norm_nonneg h)
        _ = ((d : ℝ) * C3 * B * (W / T)) * ‖h‖ := by ring
    have hd_term : ‖R⁻¹ • (fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0 h (w z - w zc))‖ ≤
        ((d : ℝ) * C2 * B * (W / T)) * ‖h‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
      have hinner : ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0 h (w z - w zc)‖ ≤ (C2 * ‖h‖) * (B * ((d : ℝ) * W)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (h2_bd u0 hu0_cb) (norm_nonneg h)))
            hw_lip (norm_nonneg _) (by positivity))
      calc R⁻¹ * ‖fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0 h (w z - w zc)‖
          ≤ R⁻¹ * ((C2 * ‖h‖) * (B * ((d : ℝ) * W))) := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hR_pos.le)
        _ = ((d : ℝ) * C2 * B * (W / R)) * ‖h‖ := by ring
        _ ≤ ((d : ℝ) * C2 * B * (W / T)) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWR_le_WT (by positivity)) (norm_nonneg h)
    have h4 := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)) hd_term)
    have hcoef : (d : ℝ) * C2 + (d : ℝ) * C1 + (d : ℝ) * C3 + (d : ℝ) * C2 ≤ 2 * (d : ℝ) * (C1 + C2 + C3) := by
      have hpos_d1 : 0 ≤ (d : ℝ) * C1 := mul_nonneg hd_pos.le hC1_pos.le
      have hpos_d3 : 0 ≤ (d : ℝ) * C3 := mul_nonneg hd_pos.le hC3_pos.le
      linarith only [hpos_d1, hpos_d3]
    calc _ ≤ ((d : ℝ) * C2 + (d : ℝ) * C1 + (d : ℝ) * C3 + (d : ℝ) * C2) * (B * (W / T) * ‖h‖) := by linarith only [h4]
      _ ≤ (2 * (d : ℝ) * (C1 + C2 + C3)) * (B * (W / T) * ‖h‖) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (2 * (d : ℝ) * (C1 + C2 + C3)) * B * (W / T) * ‖h‖ := by ring
  dsimp only
  intro u hu v hv
  have huB : u ∈ B_zc := boxSet_subset_closedBall d z0 hW_pos.le hu
  have hvB : v ∈ B_zc := boxSet_subset_closedBall d z0 hW_pos.le hv
  have hφ_u : fderiv ℝ (eaMicro d hd U R) u (w u) = φ u := by
    dsimp only [φ]; rw [fderiv_eaMicro_eq_eaUnit d hd U hR_pos (hB_in_half u huB).2]
  have hφ_v : fderiv ℝ (eaMicro d hd U R) v (w v) = φ v := by
    dsimp only [φ]; rw [fderiv_eaMicro_eq_eaUnit d hd U hR_pos (hB_in_half v hvB).2]
  rw [hφ_u, hφ_v]
  let g : Ed d → E d := fun z => φ z - L0 z
  have hg_mvt : ‖g u - g v‖ ≤ (2 * (d : ℝ) * (C1 + C2 + C3)) * B * (W / T) * ‖u - v‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hφ_fderiv z hz).sub L0.hasFDerivAt).differentiableAt)
      (fun z hz => by
        change ‖fderiv ℝ (φ - ⇑L0) z‖ ≤ _
        rw [((hφ_fderiv z hz).sub L0.hasFDerivAt).fderiv]; exact hφ_diff_bd z hz)
      (convex_closedBall zc ((d : ℝ) * W)) hvB huB
  have hguv : g u - g v = (φ u - φ v) - L0 (u - v) := by
    dsimp only [g]; rw [map_sub]; abel
  rwa [← hguv]

/-- First-order Taylor approximation of `ψ(z) = fderiv (eaMicro U R) z (w z)` across a `W`-box,
and exact construction of the linearized matrix `M_D` with `trace M_D = EqualAreaDiv.eucDiv d w zc`. -/
private lemma push_vec_linearization (d : ℕ) (hd : 2 ≤ d) :
    ∃ C_M C_vlin : ℝ, 0 < C_M ∧ 0 < C_vlin ∧
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R W T B : ℝ}, 1 ≤ R → 1 ≤ W → W ≤ T → T ≤ R / 16 → 2 * ((d : ℝ) * W) ≤ R / 8 → 0 ≤ B →
        ∀ (z0 : Ed d),
          let zc := boxCenter d z0 W
          let u0 := R⁻¹ • zc
          let A_D := chartDist d hd u0
          (hu0 : ‖u0‖ ≤ 1 / 8) → ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 16 →
          ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
            (∀ u : Ed d, ‖w u‖ ≤ B * T) →
            (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
            (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) →
            ∃ (M_D : Ed d →L[ℝ] Ed d) (L0 : Ed d →L[ℝ] E d),
              LinearMap.trace ℝ (Ed d) M_D.toLinearMap = EqualAreaDiv.eucDiv d w zc ∧
              ‖M_D‖ ≤ C_M * B ∧
              (∀ h : Ed d, tanFrameAdj d hd U u0 (L0 h) = (M_D.comp A_D) h) ∧
              (∀ h : Ed d, ‖L0 h‖ ≤ C_vlin * B * ‖h‖) ∧
              (∀ u ∈ boxSet d z0 W, ∀ v ∈ boxSet d z0 W,
                ‖(fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)) - L0 (u - v)‖ ≤
                  C_vlin * B * (W / T) * ‖u - v‖ ∧
                ‖fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)‖ ≤
                  C_vlin * B * ‖u - v‖) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨C1, hC1_pos, hC1⟩ := eaUnit_iteratedFDeriv_bound d hd 1
  obtain ⟨C2, hC2_pos, hC2⟩ := eaUnit_iteratedFDeriv_bound d hd 2
  obtain ⟨C3, hC3_pos, hC3⟩ := eaUnit_iteratedFDeriv_bound d hd 3
  let C_M : ℝ := 2 * (2 + C2)
  let C_vlin : ℝ := 4 * (d : ℝ) * (C1 + C2 + C3) + 1
  refine ⟨C_M, C_vlin, by positivity, by positivity,
    fun U {R W T B} hR1 hW1 hWT hTR h2dW hB z0 hu0 hA16 {w} hw hw0 hw1 hw2 => ?_⟩
  let zc : Ed d := boxCenter d z0 W
  let u0 : Ed d := R⁻¹ • zc
  let L0 : Ed d →L[ℝ] E d :=
    (fderiv ℝ (eaUnit d hd U) u0).comp (fderiv ℝ w zc) +
      R⁻¹ • ((fderiv ℝ (fderiv ℝ (eaUnit d hd U)) u0).flip (w zc))
  obtain ⟨M_D, hM_tr, hM_norm, hL0_proj, hL0_raw⟩ :=
    push_vec_linear_part d hd U hC1_pos hC2_pos hC1 hC2 hR1 hTR hB z0 hu0 hA16 hw0 hw1
  have htay := push_vec_taylor_part d hd U hC1_pos hC2_pos hC3_pos hC1 hC2 hC3 hR1 hW1 hWT hTR h2dW hB z0 hu0 hw hw0 hw1 hw2
  have hS_pos : 0 < C1 + C2 + C3 := by linarith only [hC1_pos, hC2_pos, hC3_pos]
  have hdS : 0 ≤ (d : ℝ) * (C1 + C2 + C3) := mul_nonneg hd_pos.le hS_pos.le
  have h12_le : C1 + C2 ≤ (d : ℝ) * (C1 + C2 + C3) := by
    have h1 : C1 + C2 ≤ C1 + C2 + C3 := by linarith only [hC3_pos]
    exact h1.trans (le_mul_of_one_le_left hS_pos.le hd1)
  have h2d_le : 2 * (d : ℝ) * (C1 + C2 + C3) ≤ C_vlin := by
    dsimp only [C_vlin]; linarith only [hdS]
  have h3d_le : 2 * (d : ℝ) * (C1 + C2 + C3) + (C1 + C2) ≤ C_vlin := by
    dsimp only [C_vlin]; linarith only [h12_le, hdS]
  have hT_pos : 0 < T := by linarith only [hW1, hWT]
  have hWT1 : W / T ≤ 1 := (div_le_one hT_pos).mpr hWT
  refine ⟨M_D, L0, hM_tr, hM_norm, hL0_proj, fun h => ?_, fun u hu v hv => ?_⟩
  · exact (hL0_raw h).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h12_le, h2d_le, hdS]) hB) (norm_nonneg h))
  · have ht1 : ‖(fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)) - L0 (u - v)‖ ≤
        (2 * (d : ℝ) * (C1 + C2 + C3)) * B * (W / T) * ‖u - v‖ := htay u hu v hv
    have ht1_v : ‖(fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)) - L0 (u - v)‖ ≤
        C_vlin * B * (W / T) * ‖u - v‖ :=
      ht1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2d_le hB) (div_nonneg (by linarith only [hW1]) hT_pos.le)) (norm_nonneg _))
    refine ⟨ht1_v, ?_⟩
    have htri := norm_add_le ((fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)) - L0 (u - v)) (L0 (u - v))
    rw [sub_add_cancel] at htri
    have ht1_1 : ‖(fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)) - L0 (u - v)‖ ≤
        (2 * (d : ℝ) * (C1 + C2 + C3)) * B * ‖u - v‖ :=
      ht1.trans (calc (2 * (d : ℝ) * (C1 + C2 + C3)) * B * (W / T) * ‖u - v‖
          = ((2 * (d : ℝ) * (C1 + C2 + C3)) * B * ‖u - v‖) * (W / T) := by ring
        _ ≤ ((2 * (d : ℝ) * (C1 + C2 + C3)) * B * ‖u - v‖) * 1 :=
            mul_le_mul_of_nonneg_left hWT1 (mul_nonneg (mul_nonneg (by positivity) hB) (norm_nonneg _))
        _ = (2 * (d : ℝ) * (C1 + C2 + C3)) * B * ‖u - v‖ := mul_one _)
    calc ‖fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)‖
        ≤ (2 * (d : ℝ) * (C1 + C2 + C3) + (C1 + C2)) * (B * ‖u - v‖) := by linarith only [htri, ht1_1, hL0_raw (u - v)]
      _ ≤ C_vlin * (B * ‖u - v‖) := mul_le_mul_of_nonneg_right h3d_le (mul_nonneg hB (norm_nonneg _))
      _ = C_vlin * B * ‖u - v‖ := by ring

/-- Local box linearization theorem: replaces `bivSignedOffDiag D K_chart_short` with
`H_box_deriv d L A_D (M_D.comp A_D) D` where `trace M_D = EqualAreaDiv.eucDiv d w zc`, `‖M_D‖ ≤ C_M * B`,
with error `O(B * (W / T) * W^d * L)`. -/
theorem box_linearization_bound (d : ℕ) (hd : 2 ≤ d)
    {c_sep ρ : ℝ} (hc_sep : 0 < c_sep) (hρ : 0 < ρ) :
    ∃ C_M C_lin : ℝ, 0 < C_M ∧ 0 < C_lin ∧
      ∀ (U : E d ≃ₗᵢ[ℝ] E d) {R : ℝ}, 1 ≤ R →
        ∀ (M : ℕ) (pts : Fin M → Ed d),
          (∀ p q : Fin M, p ≠ q → c_sep ≤ ‖pts p - pts q‖) →
          ∀ (z0 : Ed d) {W L T B : ℝ},
            1 ≤ W → 1 ≤ L → W ≤ T → T ≤ R / 16 → 2 * ((d : ℝ) * W) ≤ R / 8 → 0 ≤ B →
            let zc := boxCenter d z0 W
            let u0 := R⁻¹ • zc
            let A_D := chartDist d hd u0
            ‖u0‖ ≤ 1 / 8 → ‖A_D - ContinuousLinearMap.id ℝ (Ed d)‖ ≤ 1 / 16 →
            ∀ {w : Ed d → Ed d}, ContDiff ℝ (⊤ : ℕ∞) w →
              (∀ u : Ed d, ‖w u‖ ≤ B * T) →
              (∀ u : Ed d, ‖fderiv ℝ w u‖ ≤ B) →
              (∀ u : Ed d, ‖iteratedFDeriv ℝ 2 w u‖ ≤ B / T) →
              ∃ M_D : Ed d →L[ℝ] Ed d,
                LinearMap.trace ℝ (Ed d) M_D.toLinearMap = EqualAreaDiv.eucDiv d w zc ∧
                ‖M_D‖ ≤ C_M * B ∧
                |bivSignedOffDiag d M pts ρ (boxSet d z0 W) (K_chart_short d hd U R L w) -
                  H_box_deriv d L A_D (M_D.comp A_D) M pts ρ (boxSet d z0 W)| ≤
                  C_lin * B * (W / T) * W ^ d * L := by
  have hs_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C_ch, hCch_pos, hCch⟩ := eaMicro_chord_approx d hd
  obtain ⟨C_sd1, hCsd1_pos, hCsd1⟩ := shortK_deriv_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_sd2, hCsd2_pos, hCsd2⟩ := shortK_deriv2_gauss_bound ((d : ℝ) - 1) hs_pos
  obtain ⟨C_M, C_vlin, hCM_pos, hCvlin_pos, hpush⟩ := push_vec_linearization d hd
  obtain ⟨C_abs, hCabs_pos, hCabs⟩ := abs_bivSignedOffDiag_gauss_rpow_le d hd hc_sep hρ (by norm_num : (0 : ℝ) < 8)
  obtain ⟨C_int0, _, hCint0⟩ := integrable_and_integral_rpow_neg_gauss d hd (by norm_num : (0 : ℝ) < 8)
  let C_ker : ℝ := 8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * (3 * C_ch * (d : ℝ) * C_vlin + 2 * C_vlin)
  refine ⟨C_M, C_abs * C_ker, hCM_pos, by positivity,
    fun U {R} hR1 M pts hsep z0 {W L T B} hW1 hL1 hWT hTR h2dW hB hu0 hA16 {w} hw hw0 hw1 hw2 => ?_⟩
  let zc : Ed d := boxCenter d z0 W
  let u0 : Ed d := R⁻¹ • zc
  let A_D : Ed d →L[ℝ] Ed d := chartDist d hd u0
  have hR_pos : 0 < R := by linarith only [hR1]
  have hW_pos : 0 < W := by linarith only [hW1]
  have hL_pos : 0 < L := by linarith only [hL1]
  have hT_pos : 0 < T := by linarith only [hW1, hWT]
  have hu0_4 : ‖u0‖ < 1 / 4 := by linarith only [hu0]
  obtain ⟨M_D, L0, hM_tr, hM_norm, hL0_proj, hL0_norm, hpush_bd⟩ :=
    hpush U hR1 hW1 hWT hTR h2dW hB z0 hu0 hA16 hw hw0 hw1 hw2
  refine ⟨M_D, hM_tr, hM_norm, ?_⟩
  let D : Set (Ed d) := boxSet d z0 W
  have hDm : MeasurableSet D := measurableSet_boxSet d z0 W
  have hD_sub : D ⊆ Metric.closedBall zc ((d : ℝ) * W) := boxSet_subset_closedBall d z0 hW_pos.le
  have hu0_R : R • u0 = zc := smul_inv_smul₀ hR_pos.ne' zc
  have hA_bilip : ∀ h : Ed d, (1 / 2 : ℝ) * ‖h‖ ≤ ‖A_D h‖ ∧ ‖A_D h‖ ≤ 2 * ‖h‖ := fun h => by
    have hdiff : ‖A_D h - h‖ ≤ (1 / 16 : ℝ) * ‖h‖ := by
      have := (A_D - ContinuousLinearMap.id ℝ (Ed d)).le_opNorm h
      simpa using this.trans (mul_le_mul_of_nonneg_right hA16 (norm_nonneg h))
    have h1 : ‖h‖ - ‖A_D h‖ ≤ ‖A_D h - h‖ := by simpa [norm_sub_rev] using norm_sub_norm_le h (A_D h)
    have h2 : ‖A_D h‖ - ‖h‖ ≤ ‖A_D h - h‖ := norm_sub_norm_le (A_D h) h
    exact ⟨by linarith only [h1, hdiff, norm_nonneg h], by linarith only [h2, hdiff, norm_nonneg h]⟩
  let g1 : Ed d → Ed d → ℝ := K_chart_short d hd U R L w
  let g2 : Ed d → Ed d → ℝ := fun u v =>
    if u = v then 0 else
      (shortKDeriv ((d : ℝ) - 1) L ‖A_D (u - v)‖ / ‖A_D (u - v)‖) *
        inner ℝ (A_D (u - v)) ((M_D.comp A_D) (u - v))
  -- Pointwise bound on `|g1 u v - g2 u v|` for `u, v ∈ D`, `u ≠ v`!
  have hpt_diff : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      |g1 u v - g2 u v| ≤
        (C_ker * B * (W / T)) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
    intro u hu v hv huv
    have hu_zc : ‖u - R • u0‖ ≤ (d : ℝ) * W := by rw [hu0_R]; simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hu
    have hv_zc : ‖v - R • u0‖ ≤ (d : ℝ) * W := by rw [hu0_R]; simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hv
    have hRu : ‖R • u0‖ ≤ R / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
      calc R * ‖u0‖ ≤ R * (1 / 8) := mul_le_mul_of_nonneg_left hu0 hR_pos.le
        _ = R / 8 := by ring
    have huR : ‖u‖ ≤ R / 2 := by
      have htri := norm_add_le (u - R • u0) (R • u0); rw [sub_add_cancel] at htri
      linarith only [htri, hu_zc, hRu, h2dW, hR_pos]
    have hvR : ‖v‖ ≤ R / 2 := by
      have htri := norm_add_le (v - R • u0) (R • u0); rw [sub_add_cancel] at htri
      linarith only [htri, hv_zc, hRu, h2dW, hR_pos]
    have hxy_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    set ΔΦ : E d := eaMicro d hd U R u - eaMicro d hd U R v
    set Δψ : E d := fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)
    set r1 : ℝ := ‖ΔΦ‖
    set r2 : ℝ := ‖A_D (u - v)‖
    have hr1_lo : (1 / 2 : ℝ) * ‖u - v‖ ≤ r1 := (eaMicro_bilipschitz d hd U hR_pos huR hvR).1
    have hr2_lo : (1 / 2 : ℝ) * ‖u - v‖ ≤ r2 := (hA_bilip (u - v)).1
    have hr1_pos : 0 < r1 := by linarith only [hr1_lo, hxy_pos]
    have hr2_pos : 0 < r2 := by linarith only [hr2_lo, hxy_pos]
    have hchord_vec : ‖ΔΦ - tanFrame d hd U u0 hu0_4 (A_D (u - v))‖ ≤ C_ch * ((d : ℝ) * W / R) * ‖u - v‖ :=
      hCch U u0 u v hR_pos (mul_pos hd_pos hW_pos) hu0
        (by linarith only [hu_zc, mul_pos hd_pos hW_pos]) (by linarith only [hv_zc, mul_pos hd_pos hW_pos]) h2dW
    have hr_diff : |r1 - r2| ≤ C_ch * ((d : ℝ) * W / R) * ‖u - v‖ := by
      have hnt : ‖tanFrame d hd U u0 hu0_4 (A_D (u - v))‖ = r2 := (tanFrame d hd U u0 hu0_4).norm_map _
      rw [← hnt]; exact (abs_norm_sub_norm_le _ _).trans hchord_vec
    have hWR_le_WT : W / R ≤ W / T := div_le_div_of_nonneg_left hW_pos.le hT_pos (by linarith only [hTR, hR_pos])
    -- Exact inner product identity `inner (tanFrame (A_D h)) (L0 h) = inner (A_D h) ((M_D ∘ A_D) h)`
    have hinner_eq : inner ℝ (tanFrame d hd U u0 hu0_4 (A_D (u - v))) (L0 (u - v)) =
        inner ℝ (A_D (u - v)) ((M_D.comp A_D) (u - v)) := by
      rw [tanFrame_inner_eq d hd U hu0_4, hL0_proj (u - v)]
    -- Split `g1 u v - g2 u v = (φ_d r1 - φ_d r2) * inner ΔΦ Δψ + φ_d r2 * (inner ΔΦ Δψ - inner (tanFrame (A_D h)) (L0 h))`
    let φ_d : ℝ → ℝ := fun r => shortKDeriv ((d : ℝ) - 1) L r / r
    have hg_split : g1 u v - g2 u v =
        (φ_d r1 - φ_d r2) * inner ℝ ΔΦ Δψ +
        φ_d r2 * (inner ℝ ΔΦ Δψ - inner ℝ (tanFrame d hd U u0 hu0_4 (A_D (u - v))) (L0 (u - v))) := by
      dsimp only [g1, g2, K_chart_short, φ_d]; simp only [huv, ite_false]
      rw [hinner_eq]; ring
    rw [hg_split]
    -- Helper bounds for `r ≥ (1/2) ‖u - v‖`
    have hrpow_cmp : ∀ r : ℝ, (1 / 2 : ℝ) * ‖u - v‖ ≤ r →
        r ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) ∧
        Real.exp (-(r ^ 2) / (2 * L ^ 2)) ≤ Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) ∧
        r⁻¹ ≤ 2 * ‖u - v‖⁻¹ := fun r hr => by
      refine ⟨?_, ?_, ?_⟩
      · have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hr (by linarith only [hs_pos])
        rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
        have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
            Real.rpow_natCast]
        rwa [h2] at h
      · refine Real.exp_le_exp.mpr ?_
        have hsq : (1 / 4 : ℝ) * ‖u - v‖ ^ 2 ≤ r ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hr 2; ring_nf at h ⊢; linarith
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        have h8 : r ^ 2 * (8 * L ^ 2) = (4 * r ^ 2) * (2 * L ^ 2) := by ring
        rw [h8]; exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
      · have := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2) * ‖u - v‖) hr
        rwa [mul_inv, one_div, inv_inv] at this
    -- Bound Term 1 via MVT on `φ_d` between `min r1 r2` and `max r1 r2`
    let lo : ℝ := min r1 r2
    let hi : ℝ := max r1 r2
    have hlo_ge : (1 / 2 : ℝ) * ‖u - v‖ ≤ lo := le_min hr1_lo hr2_lo
    have hlo_pos : 0 < lo := by linarith only [hlo_ge, hxy_pos]
    have hφd_mvt : |φ_d r1 - φ_d r2| ≤
        (8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * ‖u - v‖⁻¹ ^ 3 *
          Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2))) * |r1 - r2| := by
      have hderiv_at : ∀ r ∈ Icc lo hi, HasDerivAt φ_d
          ((shortKDeriv2 ((d : ℝ) - 1) L r * r - shortKDeriv ((d : ℝ) - 1) L r * 1) / r ^ 2) r := fun r hr =>
        (hasDerivAt_shortKDeriv hs_pos hL_pos (lt_of_lt_of_le hlo_pos hr.1)).div (hasDerivAt_id r)
          (lt_of_lt_of_le hlo_pos hr.1).ne'
      have hderiv_bd : ∀ r ∈ Icc lo hi, ‖deriv φ_d r‖ ≤
          8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * ‖u - v‖⁻¹ ^ 3 *
            Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := fun r hr => by
        have hr_pos : 0 < r := lt_of_lt_of_le hlo_pos hr.1
        have hr_ge : (1 / 2 : ℝ) * ‖u - v‖ ≤ r := hlo_ge.trans hr.1
        rw [(hderiv_at r hr).deriv, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hr_pos)]
        have hd1_eq : deriv (shortK ((d : ℝ) - 1) L) r = shortKDeriv ((d : ℝ) - 1) L r :=
          (hasDerivAt_shortK hs_pos hL_pos hr_pos).deriv
        have hd2_eq : deriv (deriv (shortK ((d : ℝ) - 1) L)) r = shortKDeriv2 ((d : ℝ) - 1) L r := by
          have hev : deriv (shortK ((d : ℝ) - 1) L) =ᶠ[𝓝 r] shortKDeriv ((d : ℝ) - 1) L :=
            Filter.eventually_of_mem (Ioi_mem_nhds hr_pos) fun s hs => (hasDerivAt_shortK hs_pos hL_pos hs).deriv
          rw [hev.deriv_eq]; exact (hasDerivAt_shortKDeriv hs_pos hL_pos hr_pos).deriv
        have hb1 : |r * shortKDeriv ((d : ℝ) - 1) L r| ≤ C_sd1 * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) := by
          rw [← hd1_eq]; exact hCsd1 L hL_pos r hr_pos
        have hb2 : |r ^ 2 * shortKDeriv2 ((d : ℝ) - 1) L r| ≤ C_sd2 * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) := by
          rw [← hd2_eq]; exact hCsd2 L hL_pos r hr_pos
        have hnum : |shortKDeriv2 ((d : ℝ) - 1) L r * r - shortKDeriv ((d : ℝ) - 1) L r * 1| / r ^ 2 =
            |r ^ 2 * shortKDeriv2 ((d : ℝ) - 1) L r - r * shortKDeriv ((d : ℝ) - 1) L r| * r⁻¹ ^ 3 := by
          have h1 : r ^ 2 * shortKDeriv2 ((d : ℝ) - 1) L r - r * shortKDeriv ((d : ℝ) - 1) L r =
              r * (shortKDeriv2 ((d : ℝ) - 1) L r * r - shortKDeriv ((d : ℝ) - 1) L r * 1) := by ring
          rw [h1, abs_mul, abs_of_pos hr_pos]; field_simp [hr_pos.ne']
        rw [hnum]
        obtain ⟨hrp, hexp, hinv⟩ := hrpow_cmp r hr_ge
        have hinv3 : r⁻¹ ^ 3 ≤ 8 * ‖u - v‖⁻¹ ^ 3 := by
          have h3 := pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hinv 3
          rw [mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num] at h3; exact h3
        have hsum_abs : |r ^ 2 * shortKDeriv2 ((d : ℝ) - 1) L r - r * shortKDeriv ((d : ℝ) - 1) L r| ≤
            (C_sd1 + C_sd2) * ((2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
          calc _ ≤ |r ^ 2 * shortKDeriv2 ((d : ℝ) - 1) L r| + |r * shortKDeriv ((d : ℝ) - 1) L r| := abs_sub _ _
            _ ≤ (C_sd1 + C_sd2) * r ^ (-((d : ℝ) - 1)) * Real.exp (-(r ^ 2) / (2 * L ^ 2)) := by linarith only [hb1, hb2]
            _ ≤ (C_sd1 + C_sd2) * ((2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hrp (by positivity)) hexp (Real.exp_pos _).le (by positivity)
        calc _ ≤ ((C_sd1 + C_sd2) * ((2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2))) *
              (8 * ‖u - v‖⁻¹ ^ 3) :=
              mul_le_mul hsum_abs hinv3 (by positivity) (by positivity)
          _ = _ := by ring
      have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun r hr => (hderiv_at r hr).differentiableAt)
        hderiv_bd (convex_Icc lo hi) (by exact ⟨min_le_right _ _, le_max_right _ _⟩)
        (by exact ⟨min_le_left _ _, le_max_left _ _⟩)
      simpa only [Real.norm_eq_abs] using hmv
    have hinner1_le : |inner ℝ ΔΦ Δψ| ≤ (2 * C_vlin * B) * ‖u - v‖ ^ 2 := by
      have hΔΦ_le : ‖ΔΦ‖ ≤ 2 * ‖u - v‖ := (eaMicro_bilipschitz d hd U hR_pos huR hvR).2
      have hΔψ_le : ‖Δψ‖ ≤ C_vlin * B * ‖u - v‖ := (hpush_bd u hu v hv).2
      calc |inner ℝ ΔΦ Δψ| ≤ ‖ΔΦ‖ * ‖Δψ‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * ‖u - v‖) * (C_vlin * B * ‖u - v‖) := mul_le_mul hΔΦ_le hΔψ_le (norm_nonneg _) (by positivity)
        _ = (2 * C_vlin * B) * ‖u - v‖ ^ 2 := by ring
    have hTerm1 : |(φ_d r1 - φ_d r2) * inner ℝ ΔΦ Δψ| ≤
        (8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * (2 * C_ch * (d : ℝ) * C_vlin) * B * (W / T)) *
          ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
      rw [abs_mul]
      have hprod := mul_le_mul (hφd_mvt.trans (mul_le_mul_of_nonneg_left hr_diff (by positivity))) hinner1_le
        (abs_nonneg _) (by positivity)
      have hcancel : ‖u - v‖⁻¹ ^ 3 * ‖u - v‖ * ‖u - v‖ ^ 2 = 1 := by field_simp [hxy_pos.ne']
      refine hprod.trans ?_
      have heq : 8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * ‖u - v‖⁻¹ ^ 3 *
            Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) * (C_ch * ((d : ℝ) * W / R) * ‖u - v‖) * (2 * C_vlin * B * ‖u - v‖ ^ 2) =
          (8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * (2 * C_ch * (d : ℝ) * C_vlin) * B * (W / R)) *
            ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
        calc _ = (8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * (2 * C_ch * (d : ℝ) * C_vlin) * B * (W / R)) *
              (‖u - v‖⁻¹ ^ 3 * ‖u - v‖ * ‖u - v‖ ^ 2) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by ring
          _ = _ := by rw [hcancel, mul_one]
      rw [heq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWR_le_WT (by positivity))
        (Real.rpow_nonneg hxy_pos.le _)) (Real.exp_pos _).le
    -- Bound Term 2
    have hφd_r2 : |φ_d r2| ≤ 4 * C_sd1 * (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * ‖u - v‖⁻¹ ^ 2 *
        Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
      have hd1_eq : deriv (shortK ((d : ℝ) - 1) L) r2 = shortKDeriv ((d : ℝ) - 1) L r2 :=
        (hasDerivAt_shortK hs_pos hL_pos hr2_pos).deriv
      have hb1 : |r2 * shortKDeriv ((d : ℝ) - 1) L r2| ≤ C_sd1 * r2 ^ (-((d : ℝ) - 1)) * Real.exp (-(r2 ^ 2) / (2 * L ^ 2)) := by
        rw [← hd1_eq]; exact hCsd1 L hL_pos r2 hr2_pos
      have hrew : |φ_d r2| = |r2 * shortKDeriv ((d : ℝ) - 1) L r2| * r2⁻¹ ^ 2 := by
        dsimp only [φ_d]; rw [abs_div, abs_mul, abs_of_pos hr2_pos]; field_simp [hr2_pos.ne']
      rw [hrew]
      obtain ⟨hrp, hexp, hinv⟩ := hrpow_cmp r2 hr2_lo
      have hinv2 : r2⁻¹ ^ 2 ≤ 4 * ‖u - v‖⁻¹ ^ 2 := by
        have h2 := pow_le_pow_left₀ (inv_nonneg.mpr hr2_pos.le) hinv 2
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2; exact h2
      calc _ ≤ (C_sd1 * ((2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2))) *
            (4 * ‖u - v‖⁻¹ ^ 2) :=
          mul_le_mul (hb1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrp hCsd1_pos.le) hexp (Real.exp_pos _).le (by positivity)))
            hinv2 (by positivity) (by positivity)
        _ = _ := by ring
    have hinner_diff : |inner ℝ ΔΦ Δψ - inner ℝ (tanFrame d hd U u0 hu0_4 (A_D (u - v))) (L0 (u - v))| ≤
        (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin) * B * (W / T) * ‖u - v‖ ^ 2 := by
      have hid : inner ℝ ΔΦ Δψ - inner ℝ (tanFrame d hd U u0 hu0_4 (A_D (u - v))) (L0 (u - v)) =
          inner ℝ (ΔΦ - tanFrame d hd U u0 hu0_4 (A_D (u - v))) Δψ +
          inner ℝ (tanFrame d hd U u0 hu0_4 (A_D (u - v))) (Δψ - L0 (u - v)) := by
        symm
        rw [inner_sub_left ΔΦ (tanFrame d hd U u0 hu0_4 (A_D (u - v))) Δψ,
          inner_sub_right (tanFrame d hd U u0 hu0_4 (A_D (u - v))) Δψ (L0 (u - v))]
        ring
      rw [hid]
      have ha : |inner ℝ (ΔΦ - tanFrame d hd U u0 hu0_4 (A_D (u - v))) Δψ| ≤
          (C_ch * (d : ℝ) * C_vlin * B * (W / T)) * ‖u - v‖ ^ 2 := by
        calc _ ≤ ‖ΔΦ - tanFrame d hd U u0 hu0_4 (A_D (u - v))‖ * ‖Δψ‖ := abs_real_inner_le_norm _ _
          _ ≤ (C_ch * ((d : ℝ) * W / R) * ‖u - v‖) * (C_vlin * B * ‖u - v‖) :=
              mul_le_mul hchord_vec (hpush_bd u hu v hv).2 (norm_nonneg _) (by positivity)
          _ = (C_ch * (d : ℝ) * C_vlin * B * (W / R)) * ‖u - v‖ ^ 2 := by ring
          _ ≤ (C_ch * (d : ℝ) * C_vlin * B * (W / T)) * ‖u - v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWR_le_WT (by positivity)) (sq_nonneg _)
      have hb : |inner ℝ (tanFrame d hd U u0 hu0_4 (A_D (u - v))) (Δψ - L0 (u - v))| ≤
          (2 * C_vlin * B * (W / T)) * ‖u - v‖ ^ 2 := by
        have hnt : ‖tanFrame d hd U u0 hu0_4 (A_D (u - v))‖ ≤ 2 * ‖u - v‖ := by
          rw [(tanFrame d hd U u0 hu0_4).norm_map]; exact (hA_bilip (u - v)).2
        calc _ ≤ ‖tanFrame d hd U u0 hu0_4 (A_D (u - v))‖ * ‖Δψ - L0 (u - v)‖ := abs_real_inner_le_norm _ _
          _ ≤ (2 * ‖u - v‖) * (C_vlin * B * (W / T) * ‖u - v‖) :=
              mul_le_mul hnt (hpush_bd u hu v hv).1 (norm_nonneg _) (by positivity)
          _ = (2 * C_vlin * B * (W / T)) * ‖u - v‖ ^ 2 := by ring
      exact (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
    have hTerm2 : |φ_d r2 * (inner ℝ ΔΦ Δψ - inner ℝ (tanFrame d hd U u0 hu0_4 (A_D (u - v))) (L0 (u - v)))| ≤
        (4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin) * B * (W / T)) *
          ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
      rw [abs_mul]
      have hprod := mul_le_mul hφd_r2 hinner_diff (abs_nonneg _) (by positivity)
      have hcancel : ‖u - v‖⁻¹ ^ 2 * ‖u - v‖ ^ 2 = 1 := by field_simp [hxy_pos.ne']
      refine hprod.trans_eq ?_
      calc _ = (4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin) * B * (W / T)) *
            (‖u - v‖⁻¹ ^ 2 * ‖u - v‖ ^ 2) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by ring
        _ = _ := by rw [hcancel, mul_one]
    refine (abs_add_le _ _).trans ?_
    have hcoef_le : 8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * (2 * C_ch * (d : ℝ) * C_vlin) +
        4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin) ≤ C_ker := by
      dsimp only [C_ker]
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (d - 1) := pow_pos (by norm_num) (d - 1)
      have h1 : 4 * C_sd1 ≤ 8 * (C_sd1 + C_sd2) := by linarith only [hCsd1_pos, hCsd2_pos]
      have hpos_rhs : 0 ≤ (2 : ℝ) ^ (d - 1) * (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin) := by positivity
      have hle2 : 4 * C_sd1 * ((2 : ℝ) ^ (d - 1) * (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin)) ≤
          8 * (C_sd1 + C_sd2) * ((2 : ℝ) ^ (d - 1) * (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin)) :=
        mul_le_mul_of_nonneg_right h1 hpos_rhs
      have hmul1 : 4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin) =
          4 * C_sd1 * ((2 : ℝ) ^ (d - 1) * (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin)) := by ring
      have hmul2 : 8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * (2 * C_ch * (d : ℝ) * C_vlin) +
          8 * (C_sd1 + C_sd2) * ((2 : ℝ) ^ (d - 1) * (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin)) =
          8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * (3 * C_ch * (d : ℝ) * C_vlin + 2 * C_vlin) := by ring
      linarith only [hle2, hmul1, hmul2]
    have hnonneg : 0 ≤ B * (W / T) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by positivity
    calc _ ≤ (8 * (C_sd1 + C_sd2) * (2 : ℝ) ^ (d - 1) * (2 * C_ch * (d : ℝ) * C_vlin) +
            4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (C_ch * (d : ℝ) * C_vlin + 2 * C_vlin)) *
            (B * (W / T) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2))) := by
          linarith only [hTerm1, hTerm2]
      _ ≤ C_ker * (B * (W / T) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2))) :=
          mul_le_mul_of_nonneg_right hcoef_le hnonneg
      _ = _ := by ring
  -- Integrability & measurability of `g1`, `g2` on `D`
  have hg1_bd : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      |g1 u v| ≤ (4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (2 * C_vlin * B)) *
        ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := fun u hu v hv huv => by
    have hu_zc : ‖u - R • u0‖ ≤ (d : ℝ) * W := by rw [hu0_R]; simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hu
    have hv_zc : ‖v - R • u0‖ ≤ (d : ℝ) * W := by rw [hu0_R]; simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hv
    have hRu : ‖R • u0‖ ≤ R / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
      calc R * ‖u0‖ ≤ R * (1 / 8) := mul_le_mul_of_nonneg_left hu0 hR_pos.le
        _ = R / 8 := by ring
    have huR : ‖u‖ ≤ R / 2 := by
      have htri := norm_add_le (u - R • u0) (R • u0); rw [sub_add_cancel] at htri
      linarith only [htri, hu_zc, hRu, h2dW, hR_pos]
    have hvR : ‖v‖ ≤ R / 2 := by
      have htri := norm_add_le (v - R • u0) (R • u0); rw [sub_add_cancel] at htri
      linarith only [htri, hv_zc, hRu, h2dW, hR_pos]
    have hxy_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    set r1 : ℝ := ‖eaMicro d hd U R u - eaMicro d hd U R v‖
    have hr1_lo : (1 / 2 : ℝ) * ‖u - v‖ ≤ r1 := (eaMicro_bilipschitz d hd U hR_pos huR hvR).1
    have hr1_hi : r1 ≤ 2 * ‖u - v‖ := (eaMicro_bilipschitz d hd U hR_pos huR hvR).2
    have hr1_pos : 0 < r1 := by linarith only [hr1_lo, hxy_pos]
    dsimp only [g1, K_chart_short]; simp only [huv, ite_false]
    rw [abs_mul, abs_div, abs_of_pos hr1_pos]
    have hd1_eq : deriv (shortK ((d : ℝ) - 1) L) r1 = shortKDeriv ((d : ℝ) - 1) L r1 :=
      (hasDerivAt_shortK hs_pos hL_pos hr1_pos).deriv
    have hb1 : |r1 * shortKDeriv ((d : ℝ) - 1) L r1| ≤ C_sd1 * r1 ^ (-((d : ℝ) - 1)) * Real.exp (-(r1 ^ 2) / (2 * L ^ 2)) := by
      rw [← hd1_eq]; exact hCsd1 L hL_pos r1 hr1_pos
    have hsd_r1 : |shortKDeriv ((d : ℝ) - 1) L r1| / r1 ≤
        4 * C_sd1 * (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * ‖u - v‖⁻¹ ^ 2 * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
      have hrew : |shortKDeriv ((d : ℝ) - 1) L r1| / r1 = |r1 * shortKDeriv ((d : ℝ) - 1) L r1| * r1⁻¹ ^ 2 := by
        rw [abs_mul, abs_of_pos hr1_pos]; field_simp [hr1_pos.ne']
      rw [hrew]
      have hrp : r1 ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hr1_lo (by linarith only [hs_pos])
        rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
        have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
            Real.rpow_natCast]
        rwa [h2] at h
      have hexp : Real.exp (-(r1 ^ 2) / (2 * L ^ 2)) ≤ Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (1 / 4 : ℝ) * ‖u - v‖ ^ 2 ≤ r1 ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hr1_lo 2; ring_nf at h ⊢; linarith
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        have h8 : r1 ^ 2 * (8 * L ^ 2) = (4 * r1 ^ 2) * (2 * L ^ 2) := by ring
        rw [h8]; exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
      have hinv2 : r1⁻¹ ^ 2 ≤ 4 * ‖u - v‖⁻¹ ^ 2 := by
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2) * ‖u - v‖) hr1_lo
        rw [mul_inv, one_div, inv_inv] at hinv
        have h2 := pow_le_pow_left₀ (inv_nonneg.mpr hr1_pos.le) hinv 2
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2; exact h2
      calc _ ≤ (C_sd1 * ((2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2))) *
            (4 * ‖u - v‖⁻¹ ^ 2) :=
          mul_le_mul (hb1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrp hCsd1_pos.le) hexp (Real.exp_pos _).le (by positivity)))
            hinv2 (by positivity) (by positivity)
        _ = _ := by ring
    have hin_le : |inner ℝ (eaMicro d hd U R u - eaMicro d hd U R v)
        (fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v))| ≤
        (2 * C_vlin * B) * ‖u - v‖ ^ 2 := by
      calc _ ≤ r1 * ‖fderiv ℝ (eaMicro d hd U R) u (w u) - fderiv ℝ (eaMicro d hd U R) v (w v)‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * ‖u - v‖) * (C_vlin * B * ‖u - v‖) := mul_le_mul hr1_hi (hpush_bd u hu v hv).2 (norm_nonneg _) (by positivity)
        _ = (2 * C_vlin * B) * ‖u - v‖ ^ 2 := by ring
    have hcancel : ‖u - v‖⁻¹ ^ 2 * ‖u - v‖ ^ 2 = 1 := by field_simp [hxy_pos.ne']
    exact (mul_le_mul hsd_r1 hin_le (abs_nonneg _) (by positivity)).trans_eq (by
      calc _ = (4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (2 * C_vlin * B)) * (‖u - v‖⁻¹ ^ 2 * ‖u - v‖ ^ 2) *
            ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by ring
        _ = _ := by rw [hcancel, mul_one])
  have hg2_bd : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      |g2 u v| ≤ (4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (2 * C_M * B * 2)) *
        ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := fun u _ v _ huv => by
    have hxy_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    set r2 : ℝ := ‖A_D (u - v)‖
    have hr2_lo : (1 / 2 : ℝ) * ‖u - v‖ ≤ r2 := (hA_bilip (u - v)).1
    have hr2_hi : r2 ≤ 2 * ‖u - v‖ := (hA_bilip (u - v)).2
    have hr2_pos : 0 < r2 := by linarith only [hr2_lo, hxy_pos]
    dsimp only [g2]; simp only [huv, ite_false]
    rw [abs_mul, abs_div, abs_of_pos hr2_pos]
    have hd1_eq : deriv (shortK ((d : ℝ) - 1) L) r2 = shortKDeriv ((d : ℝ) - 1) L r2 :=
      (hasDerivAt_shortK hs_pos hL_pos hr2_pos).deriv
    have hb1 : |r2 * shortKDeriv ((d : ℝ) - 1) L r2| ≤ C_sd1 * r2 ^ (-((d : ℝ) - 1)) * Real.exp (-(r2 ^ 2) / (2 * L ^ 2)) := by
      rw [← hd1_eq]; exact hCsd1 L hL_pos r2 hr2_pos
    have hsd_r2 : |shortKDeriv ((d : ℝ) - 1) L r2| / r2 ≤
        4 * C_sd1 * (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) * ‖u - v‖⁻¹ ^ 2 * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
      have hrew : |shortKDeriv ((d : ℝ) - 1) L r2| / r2 = |r2 * shortKDeriv ((d : ℝ) - 1) L r2| * r2⁻¹ ^ 2 := by
        rw [abs_mul, abs_of_pos hr2_pos]; field_simp [hr2_pos.ne']
      rw [hrew]
      have hrp : r2 ^ (-((d : ℝ) - 1)) ≤ (2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1)) := by
        have h := Real.rpow_le_rpow_of_nonpos (z := -((d : ℝ) - 1)) (by positivity) hr2_lo (by linarith only [hs_pos])
        rw [Real.mul_rpow (by norm_num) hxy_pos.le] at h
        have h2 : (1 / 2 : ℝ) ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) := by
          rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
            show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one],
            Real.rpow_natCast]
        rwa [h2] at h
      have hexp : Real.exp (-(r2 ^ 2) / (2 * L ^ 2)) ≤ Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : (1 / 4 : ℝ) * ‖u - v‖ ^ 2 ≤ r2 ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hr2_lo 2; ring_nf at h ⊢; linarith
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
        have h8 : r2 ^ 2 * (8 * L ^ 2) = (4 * r2 ^ 2) * (2 * L ^ 2) := by ring
        rw [h8]; exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
      have hinv2 : r2⁻¹ ^ 2 ≤ 4 * ‖u - v‖⁻¹ ^ 2 := by
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2) * ‖u - v‖) hr2_lo
        rw [mul_inv, one_div, inv_inv] at hinv
        have h2 := pow_le_pow_left₀ (inv_nonneg.mpr hr2_pos.le) hinv 2
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at h2; exact h2
      calc _ ≤ (C_sd1 * ((2 : ℝ) ^ (d - 1) * ‖u - v‖ ^ (-((d : ℝ) - 1))) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2))) *
            (4 * ‖u - v‖⁻¹ ^ 2) :=
          mul_le_mul (hb1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hrp hCsd1_pos.le) hexp (Real.exp_pos _).le (by positivity)))
            hinv2 (by positivity) (by positivity)
        _ = _ := by ring
    have hin_le : |inner ℝ (A_D (u - v)) ((M_D.comp A_D) (u - v))| ≤ (2 * C_M * B * 2) * ‖u - v‖ ^ 2 := by
      have hMA_le : ‖(M_D.comp A_D) (u - v)‖ ≤ (C_M * B * 2) * ‖u - v‖ :=
        (M_D.le_opNorm _).trans (mul_le_mul hM_norm hr2_hi (norm_nonneg _) (by positivity) |>.trans_eq (by ring))
      calc _ ≤ r2 * ‖(M_D.comp A_D) (u - v)‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * ‖u - v‖) * ((C_M * B * 2) * ‖u - v‖) := mul_le_mul hr2_hi hMA_le (norm_nonneg _) (by positivity)
        _ = (2 * C_M * B * 2) * ‖u - v‖ ^ 2 := by ring
    have hcancel : ‖u - v‖⁻¹ ^ 2 * ‖u - v‖ ^ 2 = 1 := by field_simp [hxy_pos.ne']
    exact (mul_le_mul hsd_r2 hin_le (abs_nonneg _) (by positivity)).trans_eq (by
      calc _ = (4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (2 * C_M * B * 2)) * (‖u - v‖⁻¹ ^ 2 * ‖u - v‖ ^ 2) *
            ‖u - v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖u - v‖ ^ 2) / (8 * L ^ 2)) := by ring
        _ = _ := by rw [hcancel, mul_one])
  -- Measurability & Integrability of `g1`, `g2` on `D`
  have hsd_meas : Measurable (shortKDeriv ((d : ℝ) - 1) L) := by
    have hcont_pos : ContinuousOn (shortKDeriv ((d : ℝ) - 1) L) (Ioi 0) :=
      fun r hr => (hasDerivAt_shortKDeriv hs_pos hL_pos hr).continuousAt.continuousWithinAt
    have hodd : ∀ r : ℝ, shortKDeriv ((d : ℝ) - 1) L (-r) = -shortKDeriv ((d : ℝ) - 1) L r := fun r => by
      unfold shortKDeriv; simp only [neg_sq]; ring
    have hcont_neg : ContinuousOn (shortKDeriv ((d : ℝ) - 1) L) (Iio 0) := by
      have h1 : ContinuousOn (fun r : ℝ => -shortKDeriv ((d : ℝ) - 1) L (-r)) (Iio 0) :=
        (hcont_pos.comp continuousOn_neg (fun r hr => show (0 : ℝ) < -r from neg_pos.mpr hr)).neg
      exact h1.congr fun r _ => by dsimp only; rw [hodd, neg_neg]
    have hzero : shortKDeriv ((d : ℝ) - 1) L 0 = 0 := by unfold shortKDeriv; simp
    have hdecomp : shortKDeriv ((d : ℝ) - 1) L =
        (Ioi (0 : ℝ)).indicator (shortKDeriv ((d : ℝ) - 1) L) +
        (Iio (0 : ℝ)).indicator (shortKDeriv ((d : ℝ) - 1) L) := by
      ext r; simp only [Pi.add_apply]
      rcases lt_trichotomy r 0 with hlt | rfl | hgt
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using not_lt.mpr hlt.le), Set.indicator_of_mem hlt, zero_add]
      · rw [Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp), add_zero, hzero]
      · rw [Set.indicator_of_mem hgt, Set.indicator_of_notMem (by simpa [Set.mem_Iio] using not_lt.mpr hgt.le), add_zero]
    have hind_meas : ∀ {U_o : Set ℝ}, IsOpen U_o → ContinuousOn (shortKDeriv ((d : ℝ) - 1) L) U_o →
        Measurable (U_o.indicator (shortKDeriv ((d : ℝ) - 1) L)) := fun {U_o} hU hC => by
      refine measurable_of_isOpen fun s hs => ?_
      by_cases h0 : (0 : ℝ) ∈ s
      · have hpre : U_o.indicator (shortKDeriv ((d : ℝ) - 1) L) ⁻¹' s =
            (U_o ∩ shortKDeriv ((d : ℝ) - 1) L ⁻¹' s) ∪ U_oᶜ := by
          ext r; by_cases hr : r ∈ U_o <;> simp [hr, h0]
        rw [hpre]; exact (hC.isOpen_inter_preimage hU hs).measurableSet.union hU.measurableSet.compl
      · have hpre : U_o.indicator (shortKDeriv ((d : ℝ) - 1) L) ⁻¹' s =
            U_o ∩ shortKDeriv ((d : ℝ) - 1) L ⁻¹' s := by
          ext r; by_cases hr : r ∈ U_o <;> simp [hr, h0]
        rw [hpre]; exact (hC.isOpen_inter_preimage hU hs).measurableSet
    rw [hdecomp]
    exact (hind_meas isOpen_Ioi hcont_pos).add (hind_meas isOpen_Iio hcont_neg)
  have hD_in_ball : D ⊆ Metric.ball 0 (3 / 4 * R) := fun z hz => by
    have hzc : ‖z - zc‖ ≤ (d : ℝ) * W := by simpa [Metric.mem_closedBall, dist_eq_norm] using hD_sub hz
    have hzc_le : ‖zc‖ ≤ R / 8 := by
      rw [← hu0_R, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
      calc R * ‖u0‖ ≤ R * (1 / 8) := mul_le_mul_of_nonneg_left hu0 hR_pos.le
        _ = R / 8 := by ring
    rw [Metric.mem_ball, dist_zero_right]
    have htri := norm_add_le (z - zc) zc; rw [sub_add_cancel] at htri; linarith only [htri, hzc, hzc_le, h2dW, hR_pos]
  have hcont_eaM : ContinuousOn (eaMicro d hd U R) D :=
    (eaMicro_contDiffOn d hd U hR_pos).continuousOn.mono hD_in_ball
  have hcont_push : ContinuousOn (fun z => fderiv ℝ (eaMicro d hd U R) z (w z)) D := by
    have h1 : ContinuousOn (fun z => fderiv ℝ (eaUnit d hd U) (R⁻¹ • z) (w z)) D := by
      have hcd1 : ContinuousOn (fderiv ℝ (eaUnit d hd U)) (Metric.ball 0 (3 / 4)) :=
        ((eaUnit_contDiffOn d hd U).of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).continuousOn_fderiv_of_isOpen
          Metric.isOpen_ball (by norm_num)
      have hmaps : MapsTo (fun z : Ed d => R⁻¹ • z) D (Metric.ball 0 (3 / 4)) := fun z hz => by
        have hlt : ‖z‖ < 3 / 4 * R := by simpa [Metric.mem_ball, dist_zero_right] using hD_in_ball hz
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
        calc R⁻¹ * ‖z‖ < R⁻¹ * (3 / 4 * R) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hR_pos)
          _ = 3 / 4 := by field_simp [hR_pos.ne']
      exact (hcd1.comp (continuous_const_smul R⁻¹).continuousOn hmaps).clm_apply hw.continuous.continuousOn
    exact h1.congr fun z hz => by
      rw [fderiv_eaMicro_eq_eaUnit d hd U hR_pos (by simpa [Metric.mem_ball, dist_zero_right] using hD_in_ball hz)]
  have hg1_m_y : ∀ x ∈ D, AEStronglyMeasurable (g1 x) (volume.restrict D) := fun x _ => by
    have hraw : AEStronglyMeasurable (fun y =>
        (shortKDeriv ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖ /
          ‖eaMicro d hd U R x - eaMicro d hd U R y‖) *
        inner ℝ (eaMicro d hd U R x - eaMicro d hd U R y)
          (fderiv ℝ (eaMicro d hd U R) x (w x) - fderiv ℝ (eaMicro d hd U R) y (w y))) (volume.restrict D) := by
      have hnorm_m : AEMeasurable (fun y => ‖eaMicro d hd U R x - eaMicro d hd U R y‖) (volume.restrict D) :=
        (continuousOn_const.sub hcont_eaM).norm.aemeasurable hDm
      have hq : AEMeasurable (fun y => shortKDeriv ((d : ℝ) - 1) L ‖eaMicro d hd U R x - eaMicro d hd U R y‖ /
          ‖eaMicro d hd U R x - eaMicro d hd U R y‖) (volume.restrict D) :=
        (hsd_meas.comp_aemeasurable hnorm_m).div hnorm_m
      have hin : AEMeasurable (fun y => inner ℝ (eaMicro d hd U R x - eaMicro d hd U R y)
          (fderiv ℝ (eaMicro d hd U R) x (w x) - fderiv ℝ (eaMicro d hd U R) y (w y))) (volume.restrict D) :=
        ((continuousOn_const.sub hcont_eaM).inner (continuousOn_const.sub hcont_push)).aemeasurable hDm
      exact (hq.mul hin).aestronglyMeasurable
    refine hraw.congr ?_
    have hae : ∀ᵐ y ∂(volume.restrict D), y ≠ x := by
      rw [ae_iff]; push Not; exact volume_restrict_singleton_zero (by omega) D x
    filter_upwards [hae] with y hy
    dsimp only [g1, K_chart_short]; simp only [hy.symm, ite_false]
  have hg1_m_x : ∀ y ∈ D, AEStronglyMeasurable (fun x => g1 x y) (volume.restrict D) := fun y hy => by
    have heq : (fun x => g1 x y) = g1 y := funext fun x => K_chart_short_symm d hd U R L w x y
    rw [heq]; exact hg1_m_y y hy
  have hg2_m_y : ∀ x ∈ D, AEStronglyMeasurable (g2 x) (volume.restrict D) := fun x _ => by
    have hraw : AEStronglyMeasurable (fun y =>
        (shortKDeriv ((d : ℝ) - 1) L ‖A_D (x - y)‖ / ‖A_D (x - y)‖) *
        inner ℝ (A_D (x - y)) ((M_D.comp A_D) (x - y))) (volume.restrict D) := by
      have hnorm_m : Measurable (fun y : Ed d => ‖A_D (x - y)‖) :=
        (A_D.continuous.comp (continuous_const.sub continuous_id)).norm.measurable
      have hq : Measurable (fun y : Ed d => shortKDeriv ((d : ℝ) - 1) L ‖A_D (x - y)‖ / ‖A_D (x - y)‖) :=
        (hsd_meas.comp hnorm_m).div hnorm_m
      have hin : Measurable (fun y : Ed d => inner ℝ (A_D (x - y)) ((M_D.comp A_D) (x - y))) :=
        ((A_D.continuous.comp (continuous_const.sub continuous_id)).inner
          ((M_D.comp A_D).continuous.comp (continuous_const.sub continuous_id))).measurable
      exact (hq.mul hin).aestronglyMeasurable.restrict
    refine hraw.congr ?_
    have hae : ∀ᵐ y ∂(volume.restrict D), y ≠ x := by
      rw [ae_iff]; push Not; exact volume_restrict_singleton_zero (by omega) D x
    filter_upwards [hae] with y hy
    dsimp only [g2]; simp only [hy.symm, ite_false]
  have hg2_m_x : ∀ y ∈ D, AEStronglyMeasurable (fun x => g2 x y) (volume.restrict D) := fun y hy => by
    have heq : (fun x => g2 x y) = g2 y := funext fun x => by
      dsimp only [g2]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hyx : y ≠ x := Ne.symm hxy
        simp only [hxy, hyx, ite_false]
        rw [← neg_sub y x, map_neg, map_neg, norm_neg, inner_neg_neg]
    rw [heq]; exact hg2_m_y y hy
  obtain ⟨hh_int, hh_le⟩ := hCint0 hL_pos
  have hdiag_null : ∀ᵐ p : Ed d × Ed d ∂((volume.restrict D).prod (volume.restrict D)), p.1 ≠ p.2 := by
    have hmeas_ne : MeasurableSet {p : Ed d × Ed d | p.1 ≠ p.2} :=
      (isClosed_diagonal (X := Ed d)).isOpen_compl.measurableSet
    rw [Measure.ae_prod_iff_ae_ae hmeas_ne]
    refine Eventually.of_forall fun x => ?_
    rw [ae_iff]; push Not
    have heq : {y : Ed d | x = y} = ({x} : Set (Ed d)) := by ext y; simp [eq_comm]
    rw [heq]; exact volume_restrict_singleton_zero (by omega) D x
  have hcont_eaM_fst : ContinuousOn (fun p : Ed d × Ed d => eaMicro d hd U R p.1) (D ×ˢ D) :=
    hcont_eaM.comp continuousOn_fst (fun p hp => hp.1)
  have hcont_eaM_snd : ContinuousOn (fun p : Ed d × Ed d => eaMicro d hd U R p.2) (D ×ˢ D) :=
    hcont_eaM.comp continuousOn_snd (fun p hp => hp.2)
  have hcont_push_fst : ContinuousOn (fun p : Ed d × Ed d => fderiv ℝ (eaMicro d hd U R) p.1 (w p.1)) (D ×ˢ D) :=
    hcont_push.comp continuousOn_fst (fun p hp => hp.1)
  have hcont_push_snd : ContinuousOn (fun p : Ed d × Ed d => fderiv ℝ (eaMicro d hd U R) p.2 (w p.2)) (D ×ˢ D) :=
    hcont_push.comp continuousOn_snd (fun p hp => hp.2)
  have hg1_m_prod : AEStronglyMeasurable (Function.uncurry g1) ((volume.restrict D).prod (volume.restrict D)) := by
    have hDD : MeasurableSet (D ×ˢ D) := hDm.prod hDm
    have hprod_eq : (volume.restrict D).prod (volume.restrict D) = (volume.prod volume).restrict (D ×ˢ D) :=
      Measure.prod_restrict D D
    have hraw : AEStronglyMeasurable (fun p : Ed d × Ed d =>
        (shortKDeriv ((d : ℝ) - 1) L ‖eaMicro d hd U R p.1 - eaMicro d hd U R p.2‖ /
          ‖eaMicro d hd U R p.1 - eaMicro d hd U R p.2‖) *
        inner ℝ (eaMicro d hd U R p.1 - eaMicro d hd U R p.2)
          (fderiv ℝ (eaMicro d hd U R) p.1 (w p.1) - fderiv ℝ (eaMicro d hd U R) p.2 (w p.2)))
        ((volume.restrict D).prod (volume.restrict D)) := by
      rw [hprod_eq]
      have hn : AEMeasurable (fun p : Ed d × Ed d => ‖eaMicro d hd U R p.1 - eaMicro d hd U R p.2‖) ((volume.prod volume).restrict (D ×ˢ D)) :=
        (hcont_eaM_fst.sub hcont_eaM_snd).norm.aemeasurable hDD
      have hq := (hsd_meas.comp_aemeasurable hn).div hn
      have hin : AEMeasurable (fun p : Ed d × Ed d =>
          inner ℝ (eaMicro d hd U R p.1 - eaMicro d hd U R p.2)
            (fderiv ℝ (eaMicro d hd U R) p.1 (w p.1) - fderiv ℝ (eaMicro d hd U R) p.2 (w p.2)))
          ((volume.prod volume).restrict (D ×ˢ D)) :=
        (ContinuousOn.inner (𝕜 := ℝ) (hcont_eaM_fst.sub hcont_eaM_snd) (hcont_push_fst.sub hcont_push_snd)).aemeasurable hDD
      exact (hq.mul hin).aestronglyMeasurable
    refine hraw.congr ?_
    filter_upwards [hdiag_null] with p hp
    dsimp only [Function.uncurry, g1, K_chart_short]; simp only [hp, ite_false]
  have hg2_m_prod : AEStronglyMeasurable (Function.uncurry g2) ((volume.restrict D).prod (volume.restrict D)) := by
    have hraw : AEStronglyMeasurable (fun p : Ed d × Ed d =>
        (shortKDeriv ((d : ℝ) - 1) L ‖A_D (p.1 - p.2)‖ / ‖A_D (p.1 - p.2)‖) *
        inner ℝ (A_D (p.1 - p.2)) ((M_D.comp A_D) (p.1 - p.2)))
        ((volume.restrict D).prod (volume.restrict D)) := by
      have hn : Measurable (fun p : Ed d × Ed d => ‖A_D (p.1 - p.2)‖) :=
        (A_D.continuous.comp (continuous_fst.sub continuous_snd)).norm.measurable
      have hq := (hsd_meas.comp hn).div hn
      have hin : Measurable (fun p : Ed d × Ed d => inner ℝ (A_D (p.1 - p.2)) ((M_D.comp A_D) (p.1 - p.2))) :=
        (Continuous.inner (𝕜 := ℝ) (A_D.continuous.comp (continuous_fst.sub continuous_snd))
          ((M_D.comp A_D).continuous.comp (continuous_fst.sub continuous_snd))).measurable
      exact (hq.mul hin).aestronglyMeasurable
    refine hraw.congr ?_
    filter_upwards [hdiag_null] with p hp
    dsimp only [Function.uncurry, g2]; simp only [hp, ite_false]
  have hdom_int : ∀ (C0 : ℝ), 0 ≤ C0 → ∀ (g : Ed d → Ed d → ℝ),
      (∀ x ∈ D, AEStronglyMeasurable (g x) (volume.restrict D)) →
      (∀ y ∈ D, AEStronglyMeasurable (fun x => g x y) (volume.restrict D)) →
      AEStronglyMeasurable (Function.uncurry g) ((volume.restrict D).prod (volume.restrict D)) →
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → |g x y| ≤ C0 * ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) →
      (∀ x ∈ D, IntegrableOn (g x) D volume) ∧ (∀ y ∈ D, IntegrableOn (fun x => g x y) D volume) ∧
      IntegrableOn (fun x => ∫ y in D, g x y ∂volume) D volume := fun C0 hC0 g hmy hmx hm_prod hbd => by
    have hiy : ∀ x ∈ D, IntegrableOn (g x) D volume := fun x hx => by
      have hdom : Integrable (fun y : Ed d => C0 * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)))) volume := by
        have h1 : Integrable (fun y : Ed d => ‖y - x‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖y - x‖ ^ 2) / (8 * L ^ 2))) volume :=
          hh_int.comp_sub_right x
        exact (h1.congr (Eventually.of_forall fun y => by rw [norm_sub_rev])).const_mul C0
      refine hdom.integrableOn.mono' (hmy x hx) ?_
      have hae : ∀ᵐ y ∂(volume.restrict D), y ≠ x := by
        rw [ae_iff]; push Not; exact volume_restrict_singleton_zero (by omega) D x
      filter_upwards [ae_restrict_mem hDm, hae] with y hy hyx
      rw [Real.norm_eq_abs, ← mul_assoc]; exact hbd x hx y hy hyx.symm
    have hix : ∀ y ∈ D, IntegrableOn (fun x => g x y) D volume := fun y hy => by
      have hdom : Integrable (fun x : Ed d => C0 * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)))) volume :=
        (hh_int.comp_sub_right y).const_mul C0
      refine hdom.integrableOn.mono' (hmx y hy) ?_
      have hae : ∀ᵐ x ∂(volume.restrict D), x ≠ y := by
        rw [ae_iff]; push Not; exact volume_restrict_singleton_zero (by omega) D y
      filter_upwards [ae_restrict_mem hDm, hae] with x hx hxy
      rw [Real.norm_eq_abs, ← mul_assoc]; exact hbd x hx y hy hxy
    have hfinD : volume D ≠ ⊤ := by unfold D; rw [volume_boxSet_ennreal d z0 hW_pos.le]; exact ENNReal.ofReal_ne_top
    have hout : IntegrableOn (fun x => ∫ y in D, g x y ∂volume) D volume := by
      have hdom_prod : Integrable (fun p : Ed d × Ed d => C0 * (‖p.1 - p.2‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖p.1 - p.2‖ ^ 2) / (8 * L ^ 2))))
          ((volume.restrict D).prod (volume.restrict D)) := by
        have hmeas_p : AEStronglyMeasurable (fun p : Ed d × Ed d => C0 * (‖p.1 - p.2‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖p.1 - p.2‖ ^ 2) / (8 * L ^ 2))))
            ((volume.restrict D).prod (volume.restrict D)) := by
          have hn : Measurable (fun p : Ed d × Ed d => ‖p.1 - p.2‖) := (continuous_fst.sub continuous_snd).norm.measurable
          exact (((hn.pow_const _).mul ((((hn.pow_const 2).neg).div_const _).exp)).const_mul C0).aestronglyMeasurable
        refine (integrable_prod_iff hmeas_p).mpr ⟨Eventually.of_forall fun x => ?_, ?_⟩
        · exact (((hh_int.comp_sub_right x).congr (Eventually.of_forall fun y => by rw [norm_sub_rev])).const_mul C0).integrableOn
        · refine (integrableOn_const (C := C0 * (C_int0 * L)) hfinD).mono'
            (hmeas_p.norm.integral_prod_right') ?_
          filter_upwards [ae_restrict_mem hDm] with x _
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hnorm_eq : ∀ y : Ed d, ‖C0 * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)))‖ =
              C0 * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) := fun y =>
            Real.norm_of_nonneg (mul_nonneg hC0 (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le))
          simp_rw [hnorm_eq]
          have hle1 : ∫ y in D, C0 * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) ∂volume ≤
              ∫ y : Ed d, C0 * (‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2))) ∂volume :=
            setIntegral_le_integral (((hh_int.comp_sub_right x).congr (Eventually.of_forall fun y => by rw [norm_sub_rev])).const_mul C0)
              (Eventually.of_forall fun _ => by positivity)
          refine hle1.trans ?_
          rw [integral_const_mul]
          have hshift : ∫ y : Ed d, ‖x - y‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖x - y‖ ^ 2) / (8 * L ^ 2)) ∂volume =
              ∫ v : Ed d, ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2)) ∂volume := by
            have h1 := integral_sub_right_eq_self (μ := (volume : Measure (Ed d))) (fun v : Ed d => ‖v‖ ^ (-((d : ℝ) - 1)) * Real.exp (-(‖v‖ ^ 2) / (8 * L ^ 2))) x
            simpa only [norm_sub_rev] using h1
          rw [hshift]; exact mul_le_mul_of_nonneg_left hh_le hC0
      have hg_prod : Integrable (Function.uncurry g) ((volume.restrict D).prod (volume.restrict D)) := by
        refine hdom_prod.mono' hm_prod ?_
        have hmem_prod : ∀ᵐ p : Ed d × Ed d ∂((volume.restrict D).prod (volume.restrict D)), p.1 ∈ D ∧ p.2 ∈ D := by
          rw [Measure.prod_restrict D D]
          exact ae_restrict_mem (hDm.prod hDm)
        filter_upwards [hmem_prod, hdiag_null] with p hp hne
        rw [Real.norm_eq_abs, ← mul_assoc]; exact hbd p.1 hp.1 p.2 hp.2 hne
      exact hg_prod.integral_prod_left
    exact ⟨hiy, hix, hout⟩
  have hsub_eq : bivSignedOffDiag d M pts ρ D g1 - bivSignedOffDiag d M pts ρ D g2 =
      bivSignedOffDiag d M pts ρ D (fun u v => g1 u v - g2 u v) := by
    have h1 := hdom_int (4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (2 * C_vlin * B)) (by positivity) g1 hg1_m_y hg1_m_x hg1_m_prod hg1_bd
    have h2 := hdom_int (4 * C_sd1 * (2 : ℝ) ^ (d - 1) * (2 * C_M * B * 2)) (by positivity) g2 hg2_m_y hg2_m_x hg2_m_prod hg2_bd
    exact (bivSignedOffDiag_sub h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2 h2.2.2 hDm).symm
  change |bivSignedOffDiag d M pts ρ D g1 - bivSignedOffDiag d M pts ρ D g2| ≤ _
  rw [hsub_eq]
  exact (hCabs M pts hsep z0 W L (C_ker * B * (W / T)) hW1 hL1 (by positivity) D hDm Subset.rfl
    (fun u v => g1 u v - g2 u v)
    (fun x hx => (hg1_m_y x hx).sub (hg2_m_y x hx))
    (fun y hy => (hg1_m_x y hy).sub (hg2_m_x y hy))
    hpt_diff).trans_eq (by ring)

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint.PotentialDivAvgLocal
