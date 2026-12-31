import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.MobiusHarnack
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoundaryInversion

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint

/-! ### Smooth Householder frame and C^2 derivative bounds on `G_op` (near and far) -/

/-- Smooth radial unit projection `y ↦ (inner y y)^(-1/2) • y` on `E d`. -/
def unitProj {d : ℕ} (y : E d) : E d :=
  (inner ℝ y y) ^ (-(1 / 2 : ℝ)) • y

lemma unitProj_eq_inv_norm {d : ℕ} {y : E d} (hy : y ≠ 0) :
    unitProj y = ‖y‖⁻¹ • y := by
  have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  unfold unitProj
  congr 1
  rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hpos.le]
  have hexp : ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 := by push_cast; ring
  rw [hexp, Real.rpow_neg_one]

lemma unitProj_sphere {d : ℕ} (y : Sphere d) : unitProj y.1 = y.1 := by
  have hne : y.1 ≠ 0 := by
    intro h; have := norm_sphere_val y; rw [h, norm_zero] at this; norm_num at this
  rw [unitProj_eq_inv_norm hne, norm_sphere_val y, inv_one, one_smul]

lemma norm_unitProj {d : ℕ} {y : E d} (hy : y ≠ 0) : ‖unitProj y‖ = 1 := by
  rw [unitProj_eq_inv_norm hy, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (norm_pos_iff.mpr hy), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

lemma unitProj_map_isometry {d : ℕ} (U : E d ≃ₗᵢ[ℝ] E d) (y : E d) :
    unitProj (U y) = U (unitProj y) := by
  unfold unitProj
  rw [LinearIsometryEquiv.inner_map_map, map_smul]

lemma norm_pos_of_mem_ball_half {d : ℕ} (z0 : Sphere d) {y : E d}
    (hy : y ∈ Metric.ball z0.1 (1 / 2)) : 1 / 2 < ‖y‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have htri := norm_sub_norm_le z0.1 y
  rw [norm_sphere_val z0, norm_sub_rev] at htri
  linarith

lemma unitProj_dist_lt_one {d : ℕ} (z0 : Sphere d) {y : E d}
    (hy : y ∈ Metric.ball z0.1 (1 / 2)) : ‖unitProj y - z0.1‖ < 1 := by
  have hy_pos : 1 / 2 < ‖y‖ := norm_pos_of_mem_ball_half z0 hy
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have h1 : ‖unitProj y - y‖ = |1 - ‖y‖| := by
    rw [unitProj_eq_inv_norm hy_ne]
    have hsub : ‖y‖⁻¹ • y - y = (‖y‖⁻¹ - 1) • y := by rw [sub_smul, one_smul]
    have hpos : 0 < ‖y‖ := by linarith
    calc ‖‖y‖⁻¹ • y - y‖ = ‖(‖y‖⁻¹ - 1) • y‖ := by rw [hsub]
      _ = |‖y‖⁻¹ - 1| * |‖y‖| := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      _ = |(‖y‖⁻¹ - 1) * ‖y‖| := (abs_mul _ _).symm
      _ = |1 - ‖y‖| := by rw [sub_mul, inv_mul_cancel₀ hpos.ne', one_mul]
  have h2 : |1 - ‖y‖| < 1 / 2 := by
    rw [abs_lt]
    have htri1 := norm_sub_norm_le z0.1 y
    have htri2 := norm_sub_norm_le y z0.1
    rw [norm_sphere_val z0] at htri1 htri2
    rw [norm_sub_rev] at htri1
    constructor <;> linarith
  calc ‖unitProj y - z0.1‖ = ‖(unitProj y - y) + (y - z0.1)‖ := by congr 1; abel
    _ ≤ ‖unitProj y - y‖ + ‖y - z0.1‖ := norm_add_le _ _
    _ = |1 - ‖y‖| + ‖y - z0.1‖ := by rw [h1]
    _ < 1 / 2 + 1 / 2 := add_lt_add h2 hy
    _ = 1 := by norm_num

lemma inner_unitProj_add_pos {d : ℕ} (z0 : Sphere d) {y : E d}
    (hy : y ∈ Metric.ball z0.1 (1 / 2)) : 3 < inner ℝ (unitProj y + z0.1) (unitProj y + z0.1) := by
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith [norm_pos_of_mem_ball_half z0 hy])
  have hdist : ‖unitProj y - z0.1‖ < 1 := unitProj_dist_lt_one z0 hy
  rw [real_inner_self_eq_norm_sq]
  have hpar := parallelogram_law_with_norm ℝ (unitProj y) z0.1
  rw [norm_unitProj hy_ne, norm_sphere_val z0] at hpar
  nlinarith [norm_nonneg (unitProj y - z0.1)]

lemma contDiffOn_unitProj {d : ℕ} (z0 : Sphere d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (unitProj (d := d)) (Metric.ball z0.1 (1 / 2)) := by
  unfold unitProj
  have hinner : ContDiff ℝ (⊤ : ℕ∞) (fun y : E d => inner ℝ y y) :=
    contDiff_id.inner ℝ contDiff_id
  have hpow : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : E d => (inner ℝ y y) ^ (-(1 / 2 : ℝ)))
      (Metric.ball z0.1 (1 / 2)) := fun y hy => by
    have hpos : 0 < inner ℝ y y := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (by linarith [norm_pos_of_mem_ball_half z0 hy])
    exact ((hinner.contDiffAt.rpow_const_of_ne (by linarith : inner ℝ y y ≠ 0)).contDiffWithinAt)
  exact hpow.smul contDiffOn_id

/-- Smooth Householder reflection linear map around `z0`, sending `z0` to `unitProj y`. -/
def householderCLM {d : ℕ} (z0 : Sphere d) (y : E d) : E d →L[ℝ] E d :=
  let v : E d := unitProj y + z0.1
  (2 / inner ℝ v v) • (ContinuousLinearMap.smulRightL ℝ (E d) (E d) (innerSL ℝ v) v) -
    ContinuousLinearMap.id ℝ (E d)

lemma householderCLM_apply {d : ℕ} (z0 : Sphere d) (y w : E d) :
    householderCLM z0 y w =
      ((2 / inner ℝ (unitProj y + z0.1) (unitProj y + z0.1)) *
        inner ℝ (unitProj y + z0.1) w) • (unitProj y + z0.1) - w := by
  have hsr : ContinuousLinearMap.smulRightL ℝ (E d) (E d)
      (innerSL ℝ (unitProj y + z0.1)) (unitProj y + z0.1) w =
      (inner ℝ (unitProj y + z0.1) w) • (unitProj y + z0.1) := rfl
  simp only [householderCLM, FunLike.coe_sub, FunLike.coe_smul,
    Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.id_apply]
  rw [hsr, smul_smul]

lemma householderCLM_z0 {d : ℕ} (z0 : Sphere d) {y : E d}
    (hy : y ∈ Metric.ball z0.1 (1 / 2)) :
    householderCLM z0 y z0.1 = unitProj y := by
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith [norm_pos_of_mem_ball_half z0 hy])
  have hv_pos : 0 < inner ℝ (unitProj y + z0.1) (unitProj y + z0.1) :=
    lt_trans (by norm_num) (inner_unitProj_add_pos z0 hy)
  rw [householderCLM_apply]
  have h1 : inner ℝ (unitProj y + z0.1) z0.1 = inner ℝ (unitProj y) z0.1 + 1 := by
    rw [inner_add_left, inner_self_sphere z0]
  have h2 : inner ℝ (unitProj y + z0.1) (unitProj y + z0.1) = 2 * (inner ℝ (unitProj y) z0.1 + 1) := by
    rw [real_inner_self_eq_norm_sq, norm_add_sq_real, norm_unitProj hy_ne, norm_sphere_val z0]
    ring
  have hcoef : (2 / inner ℝ (unitProj y + z0.1) (unitProj y + z0.1)) *
      inner ℝ (unitProj y + z0.1) z0.1 = 1 := by
    rw [h1, h2]
    have hne : inner ℝ (unitProj y) z0.1 + 1 ≠ 0 := by linarith
    field_simp [hne]
  rw [hcoef, one_smul, add_sub_cancel_right]

lemma householderCLM_invol {d : ℕ} (z0 : Sphere d) {y : E d}
    (hy : y ∈ Metric.ball z0.1 (1 / 2)) (w : E d) :
    householderCLM z0 y (householderCLM z0 y w) = w := by
  set v : E d := unitProj y + z0.1
  have hv_ne : inner ℝ v v ≠ 0 := ne_of_gt (lt_trans (by norm_num) (inner_unitProj_add_pos z0 hy))
  rw [householderCLM_apply, householderCLM_apply]
  rw [inner_sub_right, inner_smul_right]
  have hcoef : (2 / inner ℝ v v) * ((2 / inner ℝ v v) * inner ℝ v w * inner ℝ v v - inner ℝ v w) =
      (2 / inner ℝ v v) * inner ℝ v w := by
    field_simp [hv_ne]; ring
  rw [hcoef]; abel

lemma householderCLM_norm {d : ℕ} (z0 : Sphere d) {y : E d}
    (hy : y ∈ Metric.ball z0.1 (1 / 2)) (w : E d) :
    ‖householderCLM z0 y w‖ = ‖w‖ := by
  set v : E d := unitProj y + z0.1
  have hv_ne : inner ℝ v v ≠ 0 := ne_of_gt (lt_trans (by norm_num) (inner_unitProj_add_pos z0 hy))
  have hsq : ‖householderCLM z0 y w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [householderCLM_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_left, ← real_inner_self_eq_norm_sq v]
    simp only [conj_trivial]
    field_simp [hv_ne]; ring
  nlinarith [norm_nonneg (householderCLM z0 y w), norm_nonneg w]

def householderIso {d : ℕ} (z0 : Sphere d) {y : E d}
    (hy : y ∈ Metric.ball z0.1 (1 / 2)) : E d ≃ₗᵢ[ℝ] E d :=
  let f : E d →ₗ[ℝ] E d := (householderCLM z0 y).toLinearMap
  let e : E d ≃ₗ[ℝ] E d :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := f.map_smul
      invFun := f
      left_inv := householderCLM_invol z0 hy
      right_inv := householderCLM_invol z0 hy }
  { e with norm_map' := householderCLM_norm z0 hy }

lemma householderIso_apply {d : ℕ} (z0 : Sphere d) {y : E d}
    (hy : y ∈ Metric.ball z0.1 (1 / 2)) (w : E d) :
    householderIso z0 hy w = householderCLM z0 y w := rfl

lemma householderIso_axisRefl {d : ℕ} (z0 y : Sphere d)
    (hy : y.1 ∈ Metric.ball z0.1 (1 / 2)) (w : E d) :
    householderCLM z0 y.1 (axisRefl z0 w) = axisRefl y (householderCLM z0 y.1 w) := by
  have hz0 : householderIso z0 hy z0.1 = y.1 := by
    rw [householderIso_apply, householderCLM_z0 z0 hy, unitProj_sphere y]
  change householderIso z0 hy (axisRefl z0 w) = axisRefl y (householderIso z0 hy w)
  rw [axisRefl_apply, axisRefl_apply, map_sub, map_smul, hz0,
    ← LinearIsometryEquiv.inner_map_map (householderIso z0 hy) z0.1 w, hz0]

lemma householderCLM_map_isometry {d : ℕ} (U : E d ≃ₗᵢ[ℝ] E d) (z0 : Sphere d) (y w : E d) :
    householderCLM (restrictSphere U z0) (U y) (U w) = U (householderCLM z0 y w) := by
  rw [householderCLM_apply, householderCLM_apply]
  have hv : unitProj (U y) + (restrictSphere U z0).1 = U (unitProj y + z0.1) := by
    change unitProj (U y) + U z0.1 = U (unitProj y + z0.1)
    rw [unitProj_map_isometry, map_add]
  rw [hv, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map, map_sub, map_smul]

lemma contDiffOn_householderCLM {d : ℕ} (z0 : Sphere d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (householderCLM z0) (Metric.ball z0.1 (1 / 2)) := by
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : E d => unitProj y + z0.1) (Metric.ball z0.1 (1 / 2)) :=
    (contDiffOn_unitProj z0).add contDiffOn_const
  have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : E d => 2 / inner ℝ (unitProj y + z0.1) (unitProj y + z0.1))
      (Metric.ball z0.1 (1 / 2)) :=
    contDiffOn_const.div (hv.inner ℝ hv) fun y hy =>
      ne_of_gt (lt_trans (by norm_num) (inner_unitProj_add_pos z0 hy))
  have hinner_v : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : E d => innerSL ℝ (unitProj y + z0.1))
      (Metric.ball z0.1 (1 / 2)) :=
    (innerSL ℝ).contDiff.comp_contDiffOn hv
  have hbil_map : IsBoundedBilinearMap ℝ
      (fun p : (E d →L[ℝ] ℝ) × E d => p.1.smulRight p.2) :=
    ⟨fun f1 f2 x => ContinuousLinearMap.ext fun w => by
        change (f1 w + f2 w) • x = f1 w • x + f2 w • x; exact add_smul _ _ _,
     fun c f x => ContinuousLinearMap.ext fun w => by
        change (c * f w) • x = c • (f w • x); exact mul_smul _ _ _,
     fun f x1 x2 => ContinuousLinearMap.ext fun w => by
        change f w • (x1 + x2) = f w • x1 + f w • x2; exact smul_add _ _ _,
     fun c f x => ContinuousLinearMap.ext fun w => by
        change f w • (c • x) = c • (f w • x); exact smul_comm _ _ _,
     ⟨1, zero_lt_one, fun f x => by
        rw [one_mul, ContinuousLinearMap.norm_smulRight_apply]⟩⟩
  have hbil : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y : E d => ContinuousLinearMap.smulRightL ℝ (E d) (E d) (innerSL ℝ (unitProj y + z0.1))
        (unitProj y + z0.1)) (Metric.ball z0.1 (1 / 2)) :=
    hbil_map.contDiff.comp_contDiffOn (hinner_v.prodMk hv)
  exact (hden.smul hbil).sub contDiffOn_const

/-- Uniform dimension-only C^2 bounds on `unitProj` and `householderCLM` on `ball z0 (1/4)`. -/
lemma exists_frame_C2_bounds (d : ℕ) :
    ∃ C_fr : ℝ, 1 ≤ C_fr ∧
      ∀ (z0 : Sphere d) (y : E d), y ∈ Metric.ball z0.1 (1 / 4) →
        (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (unitProj (d := d)) y‖ ≤ C_fr) ∧
        (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (householderCLM z0) y‖ ≤ C_fr) := by
  let S : Set (E d) := Metric.closedBall (e0 d).1 (1 / 4)
  have hS_sub : S ⊆ Metric.ball (e0 d).1 (1 / 2) := Metric.closedBall_subset_ball (by norm_num)
  have hS_comp : IsCompact S := isCompact_closedBall _ _
  have hS_ne : S.Nonempty := ⟨(e0 d).1, Metric.mem_closedBall_self (by norm_num)⟩
  have hopen : IsOpen (Metric.ball (e0 d).1 (1 / 2)) := Metric.isOpen_ball
  have hcont_u : ∀ k ≤ 2, ContinuousOn (fun y : E d => ‖iteratedFDeriv ℝ k (unitProj (d := d)) y‖) S :=
    fun k _ => by
      have hc := ((contDiffOn_unitProj (e0 d)).continuousOn_iteratedFDerivWithin
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ (⊤ : ℕ∞))) hopen.uniqueDiffOn).mono hS_sub
      exact (hc.congr fun y hy => (iteratedFDerivWithin_of_isOpen k hopen (hS_sub hy)).symm).norm
  have hcont_h : ∀ k ≤ 2, ContinuousOn (fun y : E d => ‖iteratedFDeriv ℝ k (householderCLM (e0 d)) y‖) S :=
    fun k _ => by
      have hc := ((contDiffOn_householderCLM (e0 d)).continuousOn_iteratedFDerivWithin
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ (⊤ : ℕ∞))) hopen.uniqueDiffOn).mono hS_sub
      exact (hc.congr fun y hy => (iteratedFDerivWithin_of_isOpen k hopen (hS_sub hy)).symm).norm
  obtain ⟨u0, _, hu0⟩ := hS_comp.exists_isMaxOn hS_ne (hcont_u 0 (by omega))
  obtain ⟨u1, _, hu1⟩ := hS_comp.exists_isMaxOn hS_ne (hcont_u 1 (by omega))
  obtain ⟨u2, _, hu2⟩ := hS_comp.exists_isMaxOn hS_ne (hcont_u 2 (by omega))
  obtain ⟨h0, _, hh0⟩ := hS_comp.exists_isMaxOn hS_ne (hcont_h 0 (by omega))
  obtain ⟨h1, _, hh1⟩ := hS_comp.exists_isMaxOn hS_ne (hcont_h 1 (by omega))
  obtain ⟨h2, _, hh2⟩ := hS_comp.exists_isMaxOn hS_ne (hcont_h 2 (by omega))
  let C_fr : ℝ := max 1 (max (max ‖iteratedFDeriv ℝ 0 (unitProj (d := d)) u0‖
    (max ‖iteratedFDeriv ℝ 1 (unitProj (d := d)) u1‖ ‖iteratedFDeriv ℝ 2 (unitProj (d := d)) u2‖))
    (max ‖iteratedFDeriv ℝ 0 (householderCLM (e0 d)) h0‖
      (max ‖iteratedFDeriv ℝ 1 (householderCLM (e0 d)) h1‖ ‖iteratedFDeriv ℝ 2 (householderCLM (e0 d)) h2‖)))
  refine ⟨C_fr, le_max_left _ _, fun z0 y hy => ?_⟩
  obtain ⟨U, hU⟩ := exists_isometry_map (e0 d) z0
  have hz0_eq : restrictSphere U (e0 d) = z0 := Subtype.ext hU
  let y0 : E d := U.symm y
  have hy0_S : y0 ∈ S := by
    simp only [S, Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hdist : ‖y0 - (e0 d).1‖ = ‖y - z0.1‖ := by
      dsimp [y0]; rw [← hU, ← U.norm_map, map_sub, U.apply_symm_apply]
    linarith
  have hu_bound : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (unitProj (d := d)) y0‖ ≤ C_fr := fun k hk => by
    have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk012 with rfl | rfl | rfl
    · exact le_trans (hu0 hy0_S) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    · exact le_trans (hu1 hy0_S) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _))))
    · exact le_trans (hu2 hy0_S) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hh_bound : ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (householderCLM (e0 d)) y0‖ ≤ C_fr := fun k hk => by
    have hk012 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk012 with rfl | rfl | rfl
    · exact le_trans (hh0 hy0_S) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (hh1 hy0_S) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    · exact le_trans (hh2 hy0_S) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
  constructor
  · intro k hk
    have heq : (unitProj (d := d)) ∘ U = U ∘ (unitProj (d := d)) := by
      funext x; exact unitProj_map_isometry U x
    have hnorm : ‖iteratedFDeriv ℝ k (unitProj (d := d)) (U y0)‖ =
        ‖iteratedFDeriv ℝ k (unitProj (d := d)) y0‖ := by
      rw [← U.norm_iteratedFDeriv_comp_right (unitProj (d := d)) y0, heq,
        U.norm_iteratedFDeriv_comp_left (unitProj (d := d)) y0]
    have hUy0 : U y0 = y := U.apply_symm_apply y
    rw [← hUy0, hnorm]
    exact hu_bound k hk
  · intro k hk
    let conjCLM : (E d →L[ℝ] E d) ≃ₗᵢ[ℝ] (E d →L[ℝ] E d) :=
      { toFun := fun T => U.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        invFun := fun T => U.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (T.comp U.toContinuousLinearEquiv.toContinuousLinearMap)
        map_add' := fun T1 T2 => by ext x; simp
        map_smul' := fun c T => by ext x; simp
        left_inv := fun T => by ext x; simp
        right_inv := fun T => by ext x; simp
        norm_map' := fun T => by
          refine le_antisymm ?_ ?_
          · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
            change ‖U (T (U.symm x))‖ ≤ ‖T‖ * ‖x‖
            rw [U.norm_map]
            calc ‖T (U.symm x)‖ ≤ ‖T‖ * ‖U.symm x‖ := T.le_opNorm _
              _ = ‖T‖ * ‖x‖ := by rw [U.symm.norm_map]
          · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
            have h1 := (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)).le_opNorm (U x)
            have h2 : (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (T.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (U x) = U (T x) := by
              change U (T (U.symm (U x))) = U (T x); rw [U.symm_apply_apply]
            rw [h2, U.norm_map, U.norm_map] at h1
            exact h1 }
    have heq : (householderCLM z0) ∘ U = conjCLM ∘ (householderCLM (e0 d)) := by
      funext x
      apply ContinuousLinearMap.ext
      intro w
      change householderCLM z0 (U x) w = U (householderCLM (e0 d) x (U.symm w))
      rw [← hz0_eq]
      have hw : w = U (U.symm w) := (U.apply_symm_apply w).symm
      conv_lhs => rw [hw]
      exact householderCLM_map_isometry U (e0 d) x (U.symm w)
    have hnorm : ‖iteratedFDeriv ℝ k (householderCLM z0) (U y0)‖ =
        ‖iteratedFDeriv ℝ k (householderCLM (e0 d)) y0‖ := by
      rw [← U.norm_iteratedFDeriv_comp_right (householderCLM z0) y0, heq,
        conjCLM.norm_iteratedFDeriv_comp_left (householderCLM (e0 d)) y0]
    have hUy0 : U y0 = y := U.apply_symm_apply y
    rw [← hUy0, hnorm]
    exact hh_bound k hk

/-! ### Exact near extension `G_near` of `G_op` on `ball z0 (1/4)` -/

/-- Integrand of the smooth near extension of `G_op` around `z0`. -/
def K_near (d : ℕ) (z0 : Sphere d) (φ : E d → ℝ) (y : E d) (w : Sphere d) : ℝ :=
  (2 * φ (unitProj y) - φ (householderCLM z0 y w.1) - φ (householderCLM z0 y (axisRefl z0 w.1))) /
    ‖z0.1 - w.1‖ ^ (d + 1)

/-- Smooth near extension of `G_op d φ` to `Metric.ball z0.1 (1 / 4) ⊆ E d`. -/
def G_near (d : ℕ) (z0 : Sphere d) (φ : E d → ℝ) (y : E d) : ℝ :=
  φ (unitProj y) + (2 / ((d : ℝ) - 1)) * ∫ w : Sphere d, K_near d z0 φ y w ∂(σ d)

/-- On `S^d ∩ B(z0, 1/2)`, `G_near` agrees identically with `G_op`. -/
theorem G_near_eq_G_op {d : ℕ} (z0 y : Sphere d) (hy : y.1 ∈ Metric.ball z0.1 (1 / 2))
    (φ : E d → ℝ) :
    G_near d z0 φ y.1 = G_op d φ y := by
  unfold G_near G_op K_near
  rw [unitProj_sphere y]
  congr 2
  let H : E d ≃ₗᵢ[ℝ] E d := householderIso z0 hy
  have hHz0 : H z0.1 = y.1 := by
    rw [householderIso_apply, householderCLM_z0 z0 hy, unitProj_sphere y]
  symm
  rw [← (measurePreserving_restrictSphere H).integral_comp (restrictSphere H).measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  change (2 * φ y.1 - φ (H w.1) - φ (axisRefl y (H w.1))) / ‖y.1 - H w.1‖ ^ (d + 1) =
    (2 * φ y.1 - φ (householderCLM z0 y.1 w.1) - φ (householderCLM z0 y.1 (axisRefl z0 w.1))) /
      ‖z0.1 - w.1‖ ^ (d + 1)
  have hdist : ‖y.1 - H w.1‖ = ‖z0.1 - w.1‖ := by
    rw [← hHz0, ← map_sub, H.norm_map]
  have hrefl : axisRefl y (H w.1) = householderCLM z0 y.1 (axisRefl z0 w.1) :=
    (householderIso_axisRefl z0 y hy w.1).symm
  rw [hdist, hrefl]; rfl

/-- Exact 1D FTC identity for the radial + symmetric second difference in `K_near`. -/
private lemma exact_symm_diff_integral {d : ℕ} {φ : E d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (u q : E d) (t : ℝ) :
    2 * φ u - φ ((1 - t) • u + q) - φ ((1 - t) • u - q) =
      2 * t * (∫ τ in (0 : ℝ)..1, fderiv ℝ φ ((1 - τ * t) • u) u) -
      ∫ τ in (0 : ℝ)..1, (1 - τ) *
        (fderiv ℝ (fderiv ℝ φ) ((1 - t) • u + τ • q) q q +
         fderiv ℝ (fderiv ℝ φ) ((1 - t) • u - τ • q) q q) := by
  -- Part 1: radial FTC `φ u - φ ((1 - t) • u) = t * ∫_0^1 Dφ((1 - τ t) u)[u] dτ`
  have hpart1 : φ u - φ ((1 - t) • u) = t * ∫ τ in (0 : ℝ)..1, fderiv ℝ φ ((1 - τ * t) • u) u := by
    let g1 : ℝ → ℝ := fun τ => φ ((1 - τ * t) • u)
    have hder1 : ∀ τ : ℝ, HasDerivAt g1 (-t * fderiv ℝ φ ((1 - τ * t) • u) u) τ := fun τ => by
      have hlin : HasDerivAt (fun s : ℝ => (1 - s * t) • u) ((-t) • u) τ := by
        have hsc : HasDerivAt (fun s : ℝ => 1 - s * t) (-t) τ :=
          (((hasDerivAt_id τ).mul_const t).const_sub (1 : ℝ)).congr_deriv (by ring)
        exact hsc.smul_const u
      have hc := (hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt τ hlin
      exact hc.congr_deriv (by rw [map_smul, smul_eq_mul])
    have hcont1 : Continuous (fun τ : ℝ => -t * fderiv ℝ φ ((1 - τ * t) • u) u) :=
      continuous_const.mul (((hφ.continuous_fderiv (by norm_num)).comp
        ((continuous_const.sub (continuous_id.mul continuous_const)).smul continuous_const)).clm_apply
          continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hder1 τ)
      (hcont1.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_const_mul] at hftc
    dsimp [g1] at hftc
    simp only [one_mul, zero_mul, sub_zero, one_smul] at hftc
    linarith
  -- Part 2: symmetric 2nd-order FTC for `p = (1 - t) • u`
  let p : E d := (1 - t) • u
  have hpart2 : φ (p + q) + φ (p - q) - 2 * φ p =
      ∫ τ in (0 : ℝ)..1, (1 - τ) *
        (fderiv ℝ (fderiv ℝ φ) (p + τ • q) q q + fderiv ℝ (fderiv ℝ φ) (p - τ • q) q q) := by
    let g : ℝ → ℝ := fun s => φ (p + s • q)
    let g' : ℝ → ℝ := fun s => fderiv ℝ φ (p + s • q) q
    let g'' : ℝ → ℝ := fun s => fderiv ℝ (fderiv ℝ φ) (p + s • q) q q
    have hg1 : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s => by
      have hl : HasDerivAt (fun r : ℝ => p + r • q) ((1 : ℝ) • q) s :=
        ((hasDerivAt_id s).smul_const q).const_add p
      exact ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s hl).congr_deriv
        (by rw [one_smul])
    have hg2 : ∀ s : ℝ, HasDerivAt g' (g'' s) s := fun s => by
      have hl : HasDerivAt (fun r : ℝ => p + r • q) ((1 : ℝ) • q) s :=
        ((hasDerivAt_id s).smul_const q).const_add p
      have hfd := ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (p + s • q)).hasFDerivAt
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp (p + s • q) hfd).comp_hasDerivAt s hl
      exact hcomp.congr_deriv (by
        simp only [one_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]; rfl)
    let h : ℝ → ℝ := fun τ => (1 - τ) * (g' τ - g' (-τ)) + (g τ + g (-τ))
    have hh_der : ∀ τ : ℝ, HasDerivAt h ((1 - τ) * (g'' τ + g'' (-τ))) τ := fun τ => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) τ :=
        ((hasDerivAt_id τ).const_sub (1 : ℝ)).congr_deriv (by ring)
      have hneg_g : HasDerivAt (fun s : ℝ => g (-s)) (-g' (-τ)) τ :=
        ((hg1 (-τ)).comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)
      have hneg_g' : HasDerivAt (fun s : ℝ => g' (-s)) (-g'' (-τ)) τ :=
        ((hg2 (-τ)).comp τ (hasDerivAt_neg τ)).congr_deriv (by ring)
      have hcomb := (h1.mul ((hg2 τ).sub hneg_g')).add ((hg1 τ).add hneg_g)
      exact hcomb.congr_deriv (by dsimp only [Pi.sub_apply]; ring)
    have hcont_g'' : Continuous g'' := by
      have hcont2 : Continuous (fun x : E d => fderiv ℝ (fderiv ℝ φ) x) :=
        (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
      exact ((hcont2.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).clm_apply continuous_const
    have hcont_int : Continuous (fun τ : ℝ => (1 - τ) * (g'' τ + g'' (-τ))) :=
      (continuous_const.sub continuous_id).mul (hcont_g''.add (hcont_g''.comp continuous_neg))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hh_der τ)
      (hcont_int.intervalIntegrable 0 1)
    have h_at1 : h 1 = φ (p + q) + φ (p - q) := by
      dsimp [h, g]; simp [sub_eq_add_neg]
    have h_at0 : h 0 = 2 * φ p := by
      dsimp [h, g, g']; simp; ring
    rw [h_at1, h_at0] at hftc
    have hneg_rew : ∀ τ : ℝ, p + (-τ) • q = p - τ • q := fun τ => by
      rw [neg_smul, sub_eq_add_neg]
    simpa only [g'', hneg_rew] using hftc.symm
  linarith

private lemma iteratedFDeriv_const_mul_apply_le {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {i : ℕ} (hi : i ≤ 2) {f : E' → ℝ} {x : E'} (c : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ i (fun y => c * f y) x = c • iteratedFDeriv ℝ i f x :=
  iteratedFDeriv_const_smul_apply' (a := c) (hf.of_le (by exact_mod_cast hi))

private lemma iteratedFDeriv_add_apply_le {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {i : ℕ} (hi : i ≤ 2) {f g : E' → F'} {x : E'}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    iteratedFDeriv ℝ i (fun y => f y + g y) x = iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i g x :=
  iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast hi)) (hg.of_le (by exact_mod_cast hi))

private lemma iteratedFDeriv_sub_apply_le {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {i : ℕ} (hi : i ≤ 2) {f g : E' → F'} {x : E'}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    iteratedFDeriv ℝ i (fun y => f y - g y) x = iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i g x :=
  iteratedFDeriv_sub_apply (hf.of_le (by exact_mod_cast hi)) (hg.of_le (by exact_mod_cast hi))

/-- Helper: continuity in parameter `p` of `iteratedFDerivWithin ℝ j (fun z => F (z, p)) s y`. -/
private lemma continuous_iteratedFDeriv_slice {E' P : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : E' × P → ℝ} {s : Set E'} (hs : IsOpen s)
    (hF : ContDiffOn ℝ 2 F (s ×ˢ univ)) {y : E'} (hy : y ∈ s) {j : ℕ} (hj : j ≤ 2) :
    Continuous (fun p : P => iteratedFDerivWithin ℝ j (fun z => F (z, p)) s y) := by
  have hopen_p : IsOpen (s ×ˢ (univ : Set P)) := hs.prod isOpen_univ
  have hcont_p : ContinuousOn (fun q : E' × P =>
      (iteratedFDerivWithin ℝ j F (s ×ˢ univ) q).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E' P)) (s ×ˢ univ) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j =>
      ContinuousLinearMap.inl ℝ E' P)).continuous.comp_continuousOn
      (hF.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hopen_p.uniqueDiffOn)
  have hct : Continuous (fun p : P =>
      (iteratedFDerivWithin ℝ j F (s ×ˢ univ) (y, p)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ E' P)) :=
    continuousOn_univ.mp (hcont_p.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun p _ => ⟨hy, mem_univ p⟩))
  refine hct.congr fun p => ?_
  rw [iteratedFDerivWithin_of_isOpen j hopen_p ⟨hy, mem_univ p⟩,
    iteratedFDerivWithin_of_isOpen j hs hy]
  let g : E' × P → ℝ := fun q => F ((0, p) + q)
  have hg_cd : ContDiffOn ℝ 2 g (s ×ˢ univ) :=
    hF.comp (contDiffOn_const.add contDiffOn_id) fun q hq => by
      refine ⟨?_, mem_univ _⟩
      have hfst : ((0, p) + q).1 = q.1 := by simp
      rw [hfst]; exact hq.1
  have hinl_pre : (ContinuousLinearMap.inl ℝ E' P) ⁻¹' (s ×ˢ (univ : Set P)) = s := by
    ext z; simp [ContinuousLinearMap.inl_apply]
  have hcomp_w := (ContinuousLinearMap.inl ℝ E' P).iteratedFDerivWithin_comp_right hg_cd
    hopen_p.uniqueDiffOn (by rw [hinl_pre]; exact hs.uniqueDiffOn)
    (x := y) (by simp [ContinuousLinearMap.inl_apply, hy]) (i := j) (by exact_mod_cast hj)
  rw [hinl_pre, iteratedFDerivWithin_of_isOpen j hs hy,
    iteratedFDerivWithin_of_isOpen j hopen_p (by simp [ContinuousLinearMap.inl_apply, hy])] at hcomp_w
  have hshift := iteratedFDeriv_comp_add_left (𝕜 := ℝ) j (0, p) (f := F) (y, 0)
  simp only [Prod.mk_add_mk, zero_add, add_zero] at hshift
  have hfun : g ∘ ContinuousLinearMap.inl ℝ E' P = fun z => F (z, p) := by
    funext z; simp [g, ContinuousLinearMap.inl_apply]
  rw [hfun] at hcomp_w
  simpa only [ContinuousLinearMap.inl_apply, g, hshift] using hcomp_w.symm

/-- Helper: iterated derivative norm bound on a `C^2` composition `g ∘ f` on an open set `s`. -/
private lemma norm_iteratedFDeriv_comp_C2 {E' F' G' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {g : F' → G'} {f : E' → F'} {s : Set E'} (hs : IsOpen s)
    (hg : ContDiff ℝ 2 g) (hf : ContDiffOn ℝ 2 f s)
    {y : E'} (hy : y ∈ s) {k : ℕ} (hk : k ≤ 2) {C D : ℝ}
    (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g (f y)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f y‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (g ∘ f) y‖ ≤ (k.factorial : ℝ) * C * D ^ k := by
  rw [← iteratedFDerivWithin_of_isOpen k hs hy]
  refine norm_iteratedFDerivWithin_comp_le hg.contDiffOn hf (by exact_mod_cast hk)
    uniqueDiffOn_univ hs.uniqueDiffOn (mapsTo_univ _ _) hy
    (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hC i hi)
    (fun i h1 h2 => by rw [iteratedFDerivWithin_of_isOpen i hs hy]; exact hD i h1 h2)

/-- Helper: `iteratedFDeriv` of `fderiv ℝ φ` equals `iteratedFDeriv (k + 1) φ` in norm. -/
private lemma norm_iteratedFDeriv_fderiv_le {d : ℕ} {φ : E d → ℝ}
    {B r : ℝ} (hφ_b : ∀ j ≤ 4, ∀ x : E d, ‖iteratedFDeriv ℝ j φ x‖ ≤ B * r ^ (-(j : ℤ)))
    {k : ℕ} (hk : k ≤ 3) (x : E d) :
    ‖iteratedFDeriv ℝ k (fderiv ℝ φ) x‖ ≤ B * r ^ (-((k + 1 : ℕ) : ℤ)) := by
  rw [norm_iteratedFDeriv_fderiv]
  exact hφ_b (k + 1) (by omega) x

private lemma norm_iteratedFDeriv_fderiv2_le {d : ℕ} {φ : E d → ℝ}
    {B r : ℝ} (hφ_b : ∀ j ≤ 4, ∀ x : E d, ‖iteratedFDeriv ℝ j φ x‖ ≤ B * r ^ (-(j : ℤ)))
    {k : ℕ} (hk : k ≤ 2) (x : E d) :
    ‖iteratedFDeriv ℝ k (fderiv ℝ (fderiv ℝ φ)) x‖ ≤ B * r ^ (-((k + 2 : ℕ) : ℤ)) := by
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  exact hφ_b (k + 2) (by omega) x

private lemma zpow_neg_mono {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    r ^ (-(a : ℤ)) ≤ r ^ (-(b : ℤ)) := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hr0 b) (pow_le_pow_of_le_one hr0.le hr1 hab)

/-- Helper: `C^2` bound on `y ↦ φ (householderCLM z0 y v)` for unit `v`. -/
private lemma phi_householder_C2_bound {d : ℕ} {C_fr r B : ℝ}
    (hCfr1 : 1 ≤ C_fr) (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (z0 : Sphere d)
    (hCfr : ∀ y ∈ Metric.ball z0.1 (1 / 4),
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (unitProj (d := d)) y‖ ≤ C_fr) ∧
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (householderCLM z0) y‖ ≤ C_fr))
    {φ : E d → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hφ_b : ∀ j ≤ 4, ∀ x : E d, ‖iteratedFDeriv ℝ j φ x‖ ≤ B * r ^ (-(j : ℤ)))
    (v : E d) (hv : ‖v‖ = 1) :
    ContDiffOn ℝ 2 (fun y => φ (householderCLM z0 y v)) (Metric.ball z0.1 (1 / 4)) ∧
    ∀ y ∈ Metric.ball z0.1 (1 / 4), ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (fun y => φ (householderCLM z0 y v)) y‖ ≤ 2 * C_fr ^ 2 * B * r ^ (-(k : ℤ)) := by
  have hCfr_pos : 0 < C_fr := lt_of_lt_of_le zero_lt_one hCfr1
  let s : Set (E d) := Metric.ball z0.1 (1 / 4)
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_sub : s ⊆ Metric.ball z0.1 (1 / 2) := Metric.ball_subset_ball (by norm_num)
  have hh_cd : ContDiffOn ℝ 2 (householderCLM z0) s :=
    ((contDiffOn_householderCLM z0).of_le (by simp)).mono hs_sub
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hlin_cd : ContDiffOn ℝ 2 (fun y => householderCLM z0 y v) s :=
    (ContinuousLinearMap.apply ℝ (E d) v).contDiff.comp_contDiffOn hh_cd
  refine ⟨hφ2.comp_contDiffOn hlin_cd, fun y hy k hk => ?_⟩
  have hlin_bd : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun y => householderCLM z0 y v) y‖ ≤ C_fr := fun i hi => by
    have h1 := (ContinuousLinearMap.apply ℝ (E d) v).norm_iteratedFDeriv_comp_left
      (hh_cd.contDiffAt (hs_open.mem_nhds hy)) (by exact_mod_cast hi)
    have hop : ‖ContinuousLinearMap.apply ℝ (E d) v‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
      calc ‖T v‖ ≤ ‖T‖ * ‖v‖ := T.le_opNorm v
        _ = 1 * ‖T‖ := by rw [hv]; ring
    exact le_trans h1 (by
      calc ‖ContinuousLinearMap.apply ℝ (E d) v‖ * ‖iteratedFDeriv ℝ i (householderCLM z0) y‖
          ≤ 1 * C_fr := mul_le_mul hop ((hCfr y hy).2 i hi) (norm_nonneg _) zero_le_one
        _ = C_fr := one_mul _)
  have h1 := norm_iteratedFDeriv_comp_C2 hs_open hφ2 hlin_cd hy hk
    (C := B * r ^ (-(k : ℤ))) (D := C_fr)
    (fun i hi => le_trans (hφ_b i (by omega) _) (mul_le_mul_of_nonneg_left (zpow_neg_mono hr hr1 hi) hB))
    (fun i h1i _ => le_trans (hlin_bd i (by omega))
      (by have : C_fr ^ 1 ≤ C_fr ^ i := pow_le_pow_right₀ hCfr1 h1i; simpa using this))
  have hfac : (k.factorial : ℝ) ≤ 2 := by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num
  have hDpow : C_fr ^ k ≤ C_fr ^ 2 := pow_le_pow_right₀ hCfr1 hk
  have hBnn : 0 ≤ B * r ^ (-(k : ℤ)) := mul_nonneg hB (zpow_nonneg hr.le _)
  calc ‖iteratedFDeriv ℝ k (fun y => φ (householderCLM z0 y v)) y‖
      ≤ (k.factorial : ℝ) * (B * r ^ (-(k : ℤ))) * C_fr ^ k := h1
    _ ≤ 2 * (B * r ^ (-(k : ℤ))) * C_fr ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac hBnn) hDpow (pow_nonneg hCfr_pos.le _) (by positivity)
    _ = 2 * C_fr ^ 2 * B * r ^ (-(k : ℤ)) := by ring

/-- Helper: Term 1 of `K_near_small_bound` (`τ`-integral of `Dφ((1 - τ t_w) unitProj y)[unitProj y]`). -/
private lemma K_near_term1_bound {d : ℕ} {C_fr r B tw : ℝ}
    (hCfr1 : 1 ≤ C_fr) (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (htw_nn : 0 ≤ tw) (htw_le : tw ≤ 2) (z0 : Sphere d)
    (hCfr : ∀ y ∈ Metric.ball z0.1 (1 / 4),
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (unitProj (d := d)) y‖ ≤ C_fr) ∧
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (householderCLM z0) y‖ ≤ C_fr))
    {φ : E d → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hφ_b : ∀ j ≤ 4, ∀ x : E d, ‖iteratedFDeriv ℝ j φ x‖ ≤ B * r ^ (-(j : ℤ))) :
    ContDiffOn ℝ 2 (fun y' => ∫ τ in Ioc (0 : ℝ) 1,
        fderiv ℝ φ ((1 - τ * tw) • unitProj y') (unitProj y')) (Metric.ball z0.1 (1 / 4)) ∧
    ∀ y ∈ Metric.ball z0.1 (1 / 4), ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1,
        fderiv ℝ φ ((1 - τ * tw) • unitProj y') (unitProj y')) y‖ ≤
      12 * C_fr ^ 3 * B * r ^ (-(k : ℤ) - 1) := by
  have hCfr_pos : 0 < C_fr := lt_of_lt_of_le zero_lt_one hCfr1
  let s : Set (E d) := Metric.ball z0.1 (1 / 4)
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_sub : s ⊆ Metric.ball z0.1 (1 / 2) := Metric.ball_subset_ball (by norm_num)
  have hu_cd : ContDiffOn ℝ 2 (unitProj (d := d)) s :=
    ((contDiffOn_unitProj z0).of_le (by simp)).mono hs_sub
  have hφ_f1 : ContDiff ℝ 2 (fderiv ℝ φ) := (hφ.fderiv_right (m := 3) (by norm_num)).of_le (by norm_num)
  let F1 : E d → ℝ → ℝ := fun y' τ => fderiv ℝ φ ((1 - τ * tw) • unitProj y') (unitProj y')
  have hF1_cd : ∀ τ ∈ Ioc (0 : ℝ) 1, ContDiffOn ℝ 2 (fun y' => F1 y' τ) s := fun τ _ =>
    (hφ_f1.comp_contDiffOn (hu_cd.const_smul (1 - τ * tw))).clm_apply hu_cd
  have hF1_bd : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ y' ∈ s, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun y' => F1 y' τ) y'‖ ≤ 12 * C_fr ^ 3 * B * r ^ (-(j : ℤ) - 1) := by
    intro τ hτ y' hy' j hj
    have h1τ : |1 - τ * tw| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [hτ.1, hτ.2, htw_nn, htw_le]
    have harg_bd : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z => (1 - τ * tw) • unitProj z) y'‖ ≤ C_fr :=
      fun i hi => by
        rw [iteratedFDeriv_const_smul_apply' ((hu_cd.of_le (by exact_mod_cast hi)).contDiffAt (hs_open.mem_nhds hy')),
          norm_smul, Real.norm_eq_abs]
        exact le_trans (mul_le_mul h1τ ((hCfr y' hy').1 i hi) (norm_nonneg _) zero_le_one) (by rw [one_mul])
    have hcomp_bd : ∀ i ≤ j,
        ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ φ ((1 - τ * tw) • unitProj z)) y'‖ ≤
          2 * C_fr ^ 2 * B * r ^ (-(i : ℤ) - 1) := fun i hi => by
      have hc := norm_iteratedFDeriv_comp_C2 hs_open hφ_f1 (hu_cd.const_smul (1 - τ * tw)) hy' (k := i) (by omega)
        (C := B * r ^ (-(i : ℤ) - 1)) (D := C_fr)
        (fun m hm => by
          have hstep := norm_iteratedFDeriv_fderiv_le hφ_b (k := m) (by omega) ((1 - τ * tw) • unitProj y')
          have hmono := zpow_neg_mono hr hr1 (show m + 1 ≤ i + 1 by omega)
          have hexp : -((i + 1 : ℕ) : ℤ) = -(i : ℤ) - 1 := by omega
          rw [hexp] at hmono
          exact le_trans hstep (mul_le_mul_of_nonneg_left hmono hB))
        (fun m h1m _ => le_trans (harg_bd m (by omega))
          (by have : C_fr ^ 1 ≤ C_fr ^ m := pow_le_pow_right₀ hCfr1 h1m; simpa using this))
      have hfac : (i.factorial : ℝ) ≤ 2 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num
      have hDpow : C_fr ^ i ≤ C_fr ^ 2 := pow_le_pow_right₀ hCfr1 (by omega)
      have hBnn : 0 ≤ B * r ^ (-(i : ℤ) - 1) := mul_nonneg hB (zpow_nonneg hr.le _)
      calc ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ φ ((1 - τ * tw) • unitProj z)) y'‖
          ≤ (i.factorial : ℝ) * (B * r ^ (-(i : ℤ) - 1)) * C_fr ^ i := hc
        _ ≤ 2 * (B * r ^ (-(i : ℤ) - 1)) * C_fr ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac hBnn) hDpow (pow_nonneg hCfr_pos.le _) (by positivity)
        _ = 2 * C_fr ^ 2 * B * r ^ (-(i : ℤ) - 1) := by ring
    have hclm := norm_iteratedFDerivWithin_clm_apply
      (hφ_f1.comp_contDiffOn (hu_cd.const_smul (1 - τ * tw))) hu_cd hs_open.uniqueDiffOn hy'
      (by exact_mod_cast hj)
    rw [iteratedFDerivWithin_of_isOpen j hs_open hy'] at hclm
    refine le_trans hclm ?_
    have hterm : ∀ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun z => fderiv ℝ φ ((1 - τ * tw) • unitProj z)) s y'‖ *
          ‖iteratedFDerivWithin ℝ (j - i) (unitProj (d := d)) s y'‖ ≤
        (j.choose i : ℝ) * (2 * C_fr ^ 3 * B * r ^ (-(j : ℤ) - 1)) := fun i hi => by
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i hs_open hy', iteratedFDerivWithin_of_isOpen (j - i) hs_open hy']
      have h1 := hcomp_bd i hij
      have h2 := (hCfr y' hy').1 (j - i) (by omega)
      have hmono : r ^ (-(i : ℤ) - 1) ≤ r ^ (-(j : ℤ) - 1) := by
        have hm := zpow_neg_mono hr hr1 (show i + 1 ≤ j + 1 by omega)
        rw [show -((i + 1 : ℕ) : ℤ) = -(i : ℤ) - 1 by omega,
          show -((j + 1 : ℕ) : ℤ) = -(j : ℤ) - 1 by omega] at hm
        exact hm
      have h1' : ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ φ ((1 - τ * tw) • unitProj z)) y'‖ ≤
          2 * C_fr ^ 2 * B * r ^ (-(j : ℤ) - 1) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hmono (by positivity))
      have hprod : ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ φ ((1 - τ * tw) • unitProj z)) y'‖ *
          ‖iteratedFDeriv ℝ (j - i) (unitProj (d := d)) y'‖ ≤ 2 * C_fr ^ 3 * B * r ^ (-(j : ℤ) - 1) := by
        calc _ ≤ (2 * C_fr ^ 2 * B * r ^ (-(j : ℤ) - 1)) * C_fr :=
              mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
          _ = 2 * C_fr ^ 3 * B * r ^ (-(j : ℤ) - 1) := by ring
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_mul]
    have hch : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
      rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    rw [hch]
    have h2j : (2 : ℝ) ^ j ≤ 6 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    have hnn : 0 ≤ 2 * C_fr ^ 3 * B * r ^ (-(j : ℤ) - 1) := mul_nonneg (by positivity) (zpow_nonneg hr.le _)
    nlinarith
  have hI1_ft : HasFTaylorSeriesUpToOn 2
      (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F1 y' τ)
      (fun y' j => ∫ τ in Ioc (0 : ℝ) 1, iteratedFDerivWithin ℝ j (fun z => F1 z τ) s y') s := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound hs_open
      (bound := fun j _ => 12 * C_fr ^ 3 * B * r ^ (-(j : ℤ) - 1)) ?_ ?_ ?_ ?_
    · intro y' hy' j hj
      have hj2 : j ≤ 2 := by exact_mod_cast hj
      have hF1_unc : ContDiffOn ℝ 2 (fun p : E d × ℝ => F1 p.1 p.2) (s ×ˢ univ) := by
        have harg : ContDiffOn ℝ 2 (fun p : E d × ℝ => (1 - p.2 * tw) • unitProj p.1) (s ×ˢ univ) :=
          (contDiffOn_const.sub (contDiffOn_snd.mul contDiffOn_const)).smul (hu_cd.comp contDiffOn_fst (fun _ hp => hp.1))
        exact (hφ_f1.comp_contDiffOn harg).clm_apply (hu_cd.comp contDiffOn_fst (fun _ hp => hp.1))
      exact (continuous_iteratedFDeriv_slice hs_open hF1_unc hy' hj2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      intro y' hy' j hj
      rw [iteratedFDerivWithin_of_isOpen j hs_open hy']
      exact hF1_bd τ hτ y' hy' j (by exact_mod_cast hj)
    · intro _ _
      exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact (hF1_cd τ hτ).ftaylorSeriesWithin hs_open.uniqueDiffOn
  refine ⟨hI1_ft.contDiffOn, fun y hy k hk => ?_⟩
  have heq := hI1_ft.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hs_open.uniqueDiffOn hy
  rw [← iteratedFDerivWithin_of_isOpen k hs_open hy, ← heq]
  have hle := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (C := 12 * C_fr ^ 3 * B * r ^ (-(k : ℤ) - 1))
    (f := fun τ => iteratedFDerivWithin ℝ k (fun z => F1 z τ) s y)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [iteratedFDerivWithin_of_isOpen k hs_open hy]
      exact hF1_bd τ hτ y hy k hk)
  simpa only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, mul_one] using hle

/-- Helper: Term 2 of `K_near_small_bound` (`τ`-integral of `(1 - τ) (D²φ(p+τq)[q,q] + D²φ(p-τq)[q,q])`). -/
private lemma K_near_term2_bound {d : ℕ} {C_fr r B tw distW : ℝ}
    (hCfr1 : 1 ≤ C_fr) (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (htw_nn : 0 ≤ tw) (htw_le : tw ≤ 2) (z0 : Sphere d)
    (hCfr : ∀ y ∈ Metric.ball z0.1 (1 / 4),
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (unitProj (d := d)) y‖ ≤ C_fr) ∧
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (householderCLM z0) y‖ ≤ C_fr))
    {φ : E d → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hφ_b : ∀ j ≤ 4, ∀ x : E d, ‖iteratedFDeriv ℝ j φ x‖ ≤ B * r ^ (-(j : ℤ)))
    (wperp : E d) (hwperp_norm : ‖wperp‖ ≤ distW) (hwperp_le1 : ‖wperp‖ ≤ 1) :
    let q : E d → E d := fun y' => householderCLM z0 y' wperp
    let F2 : E d → ℝ → ℝ := fun y' τ => (1 - τ) *
      (fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj y' + τ • q y') (q y') (q y') +
       fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj y' - τ • q y') (q y') (q y'))
    ContDiffOn ℝ 2 (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F2 y' τ) (Metric.ball z0.1 (1 / 4)) ∧
    ∀ y ∈ Metric.ball z0.1 (1 / 4), ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F2 y' τ) y‖ ≤
      256 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) * distW ^ 2 := by
  intro q F2
  have hCfr_pos : 0 < C_fr := lt_of_lt_of_le zero_lt_one hCfr1
  have hdist_nn : 0 ≤ distW := le_trans (norm_nonneg _) hwperp_norm
  let s : Set (E d) := Metric.ball z0.1 (1 / 4)
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_sub : s ⊆ Metric.ball z0.1 (1 / 2) := Metric.ball_subset_ball (by norm_num)
  have hu_cd : ContDiffOn ℝ 2 (unitProj (d := d)) s :=
    ((contDiffOn_unitProj z0).of_le (by simp)).mono hs_sub
  have hh_cd : ContDiffOn ℝ 2 (householderCLM z0) s :=
    ((contDiffOn_householderCLM z0).of_le (by simp)).mono hs_sub
  have hφ_f2 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ φ)) :=
    ((hφ.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num))
  have hq_cd : ContDiffOn ℝ 2 q s :=
    (ContinuousLinearMap.apply ℝ (E d) wperp).contDiff.comp_contDiffOn hh_cd
  have hq_bd : ∀ y' ∈ s, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j q y'‖ ≤ C_fr * distW := fun y' hy' j hj => by
    have h1 := (ContinuousLinearMap.apply ℝ (E d) wperp).norm_iteratedFDeriv_comp_left
      (hh_cd.contDiffAt (hs_open.mem_nhds hy')) (by exact_mod_cast hj)
    have hop : ‖ContinuousLinearMap.apply ℝ (E d) wperp‖ ≤ ‖wperp‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => by
        rw [mul_comm]; exact T.le_opNorm wperp
    calc ‖iteratedFDeriv ℝ j q y'‖
        ≤ ‖ContinuousLinearMap.apply ℝ (E d) wperp‖ * ‖iteratedFDeriv ℝ j (householderCLM z0) y'‖ := h1
      _ ≤ ‖wperp‖ * C_fr := mul_le_mul hop ((hCfr y' hy').2 j hj) (norm_nonneg _) (norm_nonneg _)
      _ ≤ distW * C_fr := mul_le_mul_of_nonneg_right hwperp_norm hCfr_pos.le
      _ = C_fr * distW := mul_comm _ _
  have hF2_part : ∀ (sgn : ℝ), |sgn| ≤ 1 →
      ContDiffOn ℝ 2 (fun y' => fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj y' + sgn • q y') (q y') (q y')) s ∧
      ∀ y' ∈ s, ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (fun y' =>
          fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj y' + sgn • q y') (q y') (q y')) y'‖ ≤
        128 * C_fr ^ 4 * B * r ^ (-(j : ℤ) - 2) * distW ^ 2 := by
    intro sgn hsgn
    let pmap : E d → E d := fun y' => (1 - tw) • unitProj y' + sgn • q y'
    have hp_cd : ContDiffOn ℝ 2 pmap s := (hu_cd.const_smul (1 - tw)).add (hq_cd.const_smul sgn)
    have h1tw : |1 - tw| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hp_bd : ∀ y' ∈ s, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i pmap y'‖ ≤ 2 * C_fr := fun y' hy' i hi => by
      have hc1 : ContDiffAt ℝ 2 (fun z => (1 - tw) • unitProj z) y' :=
        (hu_cd.const_smul (1 - tw)).contDiffAt (hs_open.mem_nhds hy')
      have hc2 : ContDiffAt ℝ 2 (fun z => sgn • q z) y' :=
        (hq_cd.const_smul sgn).contDiffAt (hs_open.mem_nhds hy')
      dsimp [pmap]
      rw [iteratedFDeriv_add_apply_le hi hc1 hc2,
        iteratedFDeriv_const_smul_apply' ((hu_cd.of_le (by exact_mod_cast hi)).contDiffAt (hs_open.mem_nhds hy')),
        iteratedFDeriv_const_smul_apply' ((hq_cd.of_le (by exact_mod_cast hi)).contDiffAt (hs_open.mem_nhds hy'))]
      refine le_trans (norm_add_le _ _) ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have ha : |1 - tw| * ‖iteratedFDeriv ℝ i (unitProj (d := d)) y'‖ ≤ C_fr :=
        le_trans (mul_le_mul h1tw ((hCfr y' hy').1 i hi) (norm_nonneg _) zero_le_one) (by rw [one_mul])
      have hb : |sgn| * ‖iteratedFDeriv ℝ i q y'‖ ≤ C_fr := by
        have hq1 : ‖iteratedFDeriv ℝ i q y'‖ ≤ C_fr := by
          have h1 := (ContinuousLinearMap.apply ℝ (E d) wperp).norm_iteratedFDeriv_comp_left
            (hh_cd.contDiffAt (hs_open.mem_nhds hy')) (by exact_mod_cast hi)
          have hop : ‖ContinuousLinearMap.apply ℝ (E d) wperp‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T =>
              le_trans (T.le_opNorm wperp) (by rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hwperp_le1)
          exact le_trans h1 (le_trans (mul_le_mul hop ((hCfr y' hy').2 i hi) (norm_nonneg _) zero_le_one)
            (by rw [one_mul]))
        exact le_trans (mul_le_mul hsgn hq1 (norm_nonneg _) zero_le_one) (by rw [one_mul])
      linarith
    let G1 : E d → E d →L[ℝ] ℝ := fun y' => fderiv ℝ (fderiv ℝ φ) (pmap y') (q y')
    have hG0_cd : ContDiffOn ℝ 2 (fun y' => fderiv ℝ (fderiv ℝ φ) (pmap y')) s :=
      hφ_f2.comp_contDiffOn hp_cd
    have hG1_cd : ContDiffOn ℝ 2 G1 s := hG0_cd.clm_apply hq_cd
    refine ⟨hG1_cd.clm_apply hq_cd, fun y' hy' j hj => ?_⟩
    have hG0_bd : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ (fderiv ℝ φ) (pmap z)) y'‖ ≤
        8 * C_fr ^ 2 * B * r ^ (-(i : ℤ) - 2) := fun i hi => by
      have h2C1 : 1 ≤ 2 * C_fr := by linarith
      have hc := norm_iteratedFDeriv_comp_C2 hs_open hφ_f2 hp_cd hy' (k := i) hi
        (C := B * r ^ (-(i : ℤ) - 2)) (D := 2 * C_fr)
        (fun m hm => by
          have hstep := norm_iteratedFDeriv_fderiv2_le hφ_b (k := m) (by omega) (pmap y')
          have hmono := zpow_neg_mono hr hr1 (show m + 2 ≤ i + 2 by omega)
          have hexp : -((i + 2 : ℕ) : ℤ) = -(i : ℤ) - 2 := by omega
          rw [hexp] at hmono
          exact le_trans hstep (mul_le_mul_of_nonneg_left hmono hB))
        (fun m h1m _ => le_trans (hp_bd y' hy' m (by omega))
          (by have : (2 * C_fr) ^ 1 ≤ (2 * C_fr) ^ m := pow_le_pow_right₀ h2C1 h1m; simpa using this))
      have hfac : (i.factorial : ℝ) ≤ 2 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num
      have hDpow : (2 * C_fr) ^ i ≤ (2 * C_fr) ^ 2 := pow_le_pow_right₀ h2C1 hi
      have hBnn : 0 ≤ B * r ^ (-(i : ℤ) - 2) := mul_nonneg hB (zpow_nonneg hr.le _)
      calc ‖iteratedFDeriv ℝ i (fun z => fderiv ℝ (fderiv ℝ φ) (pmap z)) y'‖
          ≤ (i.factorial : ℝ) * (B * r ^ (-(i : ℤ) - 2)) * (2 * C_fr) ^ i := hc
        _ ≤ 2 * (B * r ^ (-(i : ℤ) - 2)) * (2 * C_fr) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac hBnn) hDpow (by positivity) (by positivity)
        _ = 8 * C_fr ^ 2 * B * r ^ (-(i : ℤ) - 2) := by ring
    have hG1_bd : ∀ i ≤ j, ‖iteratedFDeriv ℝ i G1 y'‖ ≤
        32 * C_fr ^ 3 * B * r ^ (-(i : ℤ) - 2) * distW := fun i hi => by
      have hclm := norm_iteratedFDerivWithin_clm_apply hG0_cd hq_cd hs_open.uniqueDiffOn hy'
        (by exact_mod_cast (show i ≤ 2 by omega))
      rw [iteratedFDerivWithin_of_isOpen i hs_open hy'] at hclm
      refine le_trans hclm ?_
      have hterm : ∀ m ∈ Finset.range (i + 1),
          (i.choose m : ℝ) * ‖iteratedFDerivWithin ℝ m (fun z => fderiv ℝ (fderiv ℝ φ) (pmap z)) s y'‖ *
            ‖iteratedFDerivWithin ℝ (i - m) q s y'‖ ≤
          (i.choose m : ℝ) * (8 * C_fr ^ 3 * B * r ^ (-(i : ℤ) - 2) * distW) := fun m hm => by
        have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [iteratedFDerivWithin_of_isOpen m hs_open hy', iteratedFDerivWithin_of_isOpen (i - m) hs_open hy']
        have hmono : r ^ (-(m : ℤ) - 2) ≤ r ^ (-(i : ℤ) - 2) := by
          have hm' := zpow_neg_mono hr hr1 (show m + 2 ≤ i + 2 by omega)
          rw [show -((m + 2 : ℕ) : ℤ) = -(m : ℤ) - 2 by omega,
            show -((i + 2 : ℕ) : ℤ) = -(i : ℤ) - 2 by omega] at hm'
          exact hm'
        have h1 : ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ (fderiv ℝ φ) (pmap z)) y'‖ ≤
            8 * C_fr ^ 2 * B * r ^ (-(i : ℤ) - 2) :=
          le_trans (hG0_bd m (by omega)) (mul_le_mul_of_nonneg_left hmono (by positivity))
        have h2 := hq_bd y' hy' (i - m) (by omega)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc _ ≤ (8 * C_fr ^ 2 * B * r ^ (-(i : ℤ) - 2)) * (C_fr * distW) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 8 * C_fr ^ 3 * B * r ^ (-(i : ℤ) - 2) * distW := by ring
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [← Finset.sum_mul]
      have hch : (∑ m ∈ Finset.range (i + 1), (i.choose m : ℝ)) = (2 : ℝ) ^ i := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      rw [hch]
      have h2i : (2 : ℝ) ^ i ≤ 4 := by
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl <;> norm_num
      have hnn : 0 ≤ 8 * C_fr ^ 3 * B * r ^ (-(i : ℤ) - 2) * distW :=
        mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hr.le _)) hdist_nn
      nlinarith
    have hclm2 := norm_iteratedFDerivWithin_clm_apply hG1_cd hq_cd hs_open.uniqueDiffOn hy'
      (by exact_mod_cast hj)
    rw [iteratedFDerivWithin_of_isOpen j hs_open hy'] at hclm2
    refine le_trans hclm2 ?_
    have hterm2 : ∀ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i G1 s y'‖ * ‖iteratedFDerivWithin ℝ (j - i) q s y'‖ ≤
        (j.choose i : ℝ) * (32 * C_fr ^ 4 * B * r ^ (-(j : ℤ) - 2) * distW ^ 2) := fun i hi => by
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i hs_open hy', iteratedFDerivWithin_of_isOpen (j - i) hs_open hy']
      have hmono : r ^ (-(i : ℤ) - 2) ≤ r ^ (-(j : ℤ) - 2) := by
        have hm' := zpow_neg_mono hr hr1 (show i + 2 ≤ j + 2 by omega)
        rw [show -((i + 2 : ℕ) : ℤ) = -(i : ℤ) - 2 by omega,
          show -((j + 2 : ℕ) : ℤ) = -(j : ℤ) - 2 by omega] at hm'
        exact hm'
      have h1 : ‖iteratedFDeriv ℝ i G1 y'‖ ≤ 32 * C_fr ^ 3 * B * r ^ (-(j : ℤ) - 2) * distW :=
        le_trans (hG1_bd i hij) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmono (by positivity)) hdist_nn)
      have h2 := hq_bd y' hy' (j - i) (by omega)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc _ ≤ (32 * C_fr ^ 3 * B * r ^ (-(j : ℤ) - 2) * distW) * (C_fr * distW) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 32 * C_fr ^ 4 * B * r ^ (-(j : ℤ) - 2) * distW ^ 2 := by ring
    refine le_trans (Finset.sum_le_sum hterm2) ?_
    rw [← Finset.sum_mul]
    have hch : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
      rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    rw [hch]
    have h2j : (2 : ℝ) ^ j ≤ 4 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    have hnn : 0 ≤ 32 * C_fr ^ 4 * B * r ^ (-(j : ℤ) - 2) * distW ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hr.le _)) (sq_nonneg _)
    nlinarith
  have hF2_cd : ∀ τ ∈ Ioc (0 : ℝ) 1, ContDiffOn ℝ 2 (fun y' => F2 y' τ) s := fun τ hτ => by
    have hτ1 : |τ| ≤ 1 := by rw [abs_of_pos hτ.1]; exact hτ.2
    have hnegτ1 : |-τ| ≤ 1 := by rw [abs_neg]; exact hτ1
    have h1 := (hF2_part τ hτ1).1
    have h2 := (hF2_part (-τ) hnegτ1).1
    have hrew : ∀ y', (1 - tw) • unitProj y' + (-τ) • q y' = (1 - tw) • unitProj y' - τ • q y' :=
      fun y' => by rw [neg_smul]; abel
    simp_rw [hrew] at h2
    exact contDiffOn_const.mul (h1.add h2)
  have hF2_bd : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ y' ∈ s, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun y' => F2 y' τ) y'‖ ≤
        256 * C_fr ^ 4 * B * r ^ (-(j : ℤ) - 2) * distW ^ 2 := by
    intro τ hτ y' hy' j hj
    have hτ1 : |τ| ≤ 1 := by rw [abs_of_pos hτ.1]; exact hτ.2
    have hnegτ1 : |-τ| ≤ 1 := by rw [abs_neg]; exact hτ1
    have h1 := hF2_part τ hτ1
    have h2 := hF2_part (-τ) hnegτ1
    have h1_at : ContDiffAt ℝ 2 (fun z => fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj z + τ • q z) (q z) (q z)) y' :=
      h1.1.contDiffAt (hs_open.mem_nhds hy')
    have h2_at : ContDiffAt ℝ 2 (fun z => fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj z - τ • q z) (q z) (q z)) y' := by
      have := h2.1.contDiffAt (hs_open.mem_nhds hy')
      simpa only [neg_smul, ← sub_eq_add_neg] using this
    dsimp [F2]
    rw [iteratedFDeriv_const_mul_apply_le hj (1 - τ) (h1_at.add h2_at),
      iteratedFDeriv_add_apply_le hj h1_at h2_at, norm_smul, Real.norm_eq_abs]
    have h1τ : |1 - τ| ≤ 1 := by rw [abs_of_nonneg (by linarith [hτ.2])]; linarith [hτ.1]
    have hb1 := h1.2 y' hy' j hj
    have hb2 : ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj z - τ • q z) (q z) (q z)) y'‖ ≤
        128 * C_fr ^ 4 * B * r ^ (-(j : ℤ) - 2) * distW ^ 2 := by
      have := h2.2 y' hy' j hj
      simpa only [neg_smul, ← sub_eq_add_neg] using this
    have hsum : ‖iteratedFDeriv ℝ j (fun z => fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj z + τ • q z) (q z) (q z)) y' +
        iteratedFDeriv ℝ j (fun z => fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj z - τ • q z) (q z) (q z)) y'‖ ≤
        256 * C_fr ^ 4 * B * r ^ (-(j : ℤ) - 2) * distW ^ 2 := by
      linarith [norm_add_le
        (iteratedFDeriv ℝ j (fun z => fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj z + τ • q z) (q z) (q z)) y')
        (iteratedFDeriv ℝ j (fun z => fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj z - τ • q z) (q z) (q z)) y')]
    exact le_trans (mul_le_mul h1τ hsum (norm_nonneg _) zero_le_one) (by rw [one_mul])
  have hI2_ft : HasFTaylorSeriesUpToOn 2
      (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F2 y' τ)
      (fun y' j => ∫ τ in Ioc (0 : ℝ) 1, iteratedFDerivWithin ℝ j (fun z => F2 z τ) s y') s := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound hs_open
      (bound := fun j _ => 256 * C_fr ^ 4 * B * r ^ (-(j : ℤ) - 2) * distW ^ 2) ?_ ?_ ?_ ?_
    · intro y' hy' j hj
      have hj2 : j ≤ 2 := by exact_mod_cast hj
      have hF2_unc : ContDiffOn ℝ 2 (fun p : E d × ℝ => F2 p.1 p.2) (s ×ˢ univ) := by
        have hu_p : ContDiffOn ℝ 2 (fun p : E d × ℝ => unitProj p.1) (s ×ˢ univ) :=
          hu_cd.comp contDiffOn_fst (fun _ hp => hp.1)
        have hq_p : ContDiffOn ℝ 2 (fun p : E d × ℝ => q p.1) (s ×ˢ univ) :=
          hq_cd.comp contDiffOn_fst (fun _ hp => hp.1)
        have hp1 : ContDiffOn ℝ 2 (fun p : E d × ℝ => (1 - tw) • unitProj p.1 + p.2 • q p.1) (s ×ˢ univ) :=
          (hu_p.const_smul (1 - tw)).add (contDiffOn_snd.smul hq_p)
        have hp2 : ContDiffOn ℝ 2 (fun p : E d × ℝ => (1 - tw) • unitProj p.1 - p.2 • q p.1) (s ×ˢ univ) :=
          (hu_p.const_smul (1 - tw)).sub (contDiffOn_snd.smul hq_p)
        exact (contDiffOn_const.sub contDiffOn_snd).mul
          ((((hφ_f2.comp_contDiffOn hp1).clm_apply hq_p).clm_apply hq_p).add
            (((hφ_f2.comp_contDiffOn hp2).clm_apply hq_p).clm_apply hq_p))
      exact (continuous_iteratedFDeriv_slice hs_open hF2_unc hy' hj2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      intro y' hy' j hj
      rw [iteratedFDerivWithin_of_isOpen j hs_open hy']
      exact hF2_bd τ hτ y' hy' j (by exact_mod_cast hj)
    · intro _ _
      exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact (hF2_cd τ hτ).ftaylorSeriesWithin hs_open.uniqueDiffOn
  refine ⟨hI2_ft.contDiffOn, fun y hy k hk => ?_⟩
  have heq := hI2_ft.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hs_open.uniqueDiffOn hy
  rw [← iteratedFDerivWithin_of_isOpen k hs_open hy, ← heq]
  have hle := norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (C := 256 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) * distW ^ 2)
    (f := fun τ => iteratedFDerivWithin ℝ k (fun z => F2 z τ) s y)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      rw [iteratedFDerivWithin_of_isOpen k hs_open hy]
      exact hF2_bd τ hτ y hy k hk)
  simpa only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, mul_one] using hle

/-- Helper: small-`w` `C^2` bound on `y ↦ K_near d z0 φ y w` via `exact_symm_diff_integral`. -/
private lemma K_near_small_bound {d : ℕ} {C_fr r B : ℝ}
    (hCfr1 : 1 ≤ C_fr) (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (z0 : Sphere d)
    (hCfr : ∀ y ∈ Metric.ball z0.1 (1 / 4),
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (unitProj (d := d)) y‖ ≤ C_fr) ∧
      (∀ k ≤ 2, ‖iteratedFDeriv ℝ k (householderCLM z0) y‖ ≤ C_fr))
    {φ : E d → ℝ} (hφ : ContDiff ℝ 4 φ)
    (hφ_b : ∀ j ≤ 4, ∀ x : E d, ‖iteratedFDeriv ℝ j φ x‖ ≤ B * r ^ (-(j : ℤ)))
    (w : Sphere d) (hw : w ≠ z0) {y : E d} (hy : y ∈ Metric.ball z0.1 (1 / 4)) {k : ℕ} (hk : k ≤ 2) :
    ‖iteratedFDeriv ℝ k (fun y' => K_near d z0 φ y' w) y‖ ≤
      400 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) * ‖z0.1 - w.1‖ ^ (-((d : ℝ) - 1)) := by
  let s : Set (E d) := Metric.ball z0.1 (1 / 4)
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_sub : s ⊆ Metric.ball z0.1 (1 / 2) := Metric.ball_subset_ball (by norm_num)
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hdist_pos : 0 < ‖z0.1 - w.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hw (Subtype.ext h.symm)))
  let tw : ℝ := ‖z0.1 - w.1‖ ^ 2 / 2
  let wperp : E d := w.1 - (inner ℝ z0.1 w.1) • z0.1
  have htw_eq : 1 - tw = inner ℝ z0.1 w.1 := by
    dsimp [tw]; rw [norm_sub_sq_sphere z0 w]; ring
  have htw_nn : 0 ≤ tw := by positivity
  have htw_le : tw ≤ 2 := by
    dsimp [tw]
    have hle : ‖z0.1 - w.1‖ ≤ 2 := by
      calc ‖z0.1 - w.1‖ ≤ ‖z0.1‖ + ‖w.1‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_sphere_val z0, norm_sphere_val w]; norm_num
    nlinarith [norm_nonneg (z0.1 - w.1)]
  have hwperp_norm : ‖wperp‖ ≤ ‖z0.1 - w.1‖ := by
    have hsq : ‖wperp‖ ^ 2 = 1 - (inner ℝ z0.1 w.1) ^ 2 := by
      dsimp [wperp]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sphere_val w,
        norm_sphere_val z0, one_pow, mul_one, inner_smul_right, real_inner_comm z0.1 w.1]
      ring
    have hsq2 : ‖z0.1 - w.1‖ ^ 2 = 2 * (1 - inner ℝ z0.1 w.1) := by
      rw [norm_sub_sq_sphere z0 w]; ring
    have hcs : |inner ℝ z0.1 w.1| ≤ 1 := by
      have := abs_real_inner_le_norm z0.1 w.1; rwa [norm_sphere_val z0, norm_sphere_val w, mul_one] at this
    have hle_sq : ‖wperp‖ ^ 2 ≤ ‖z0.1 - w.1‖ ^ 2 := by
      rw [hsq, hsq2]; nlinarith [(abs_le.mp hcs).1, (abs_le.mp hcs).2]
    nlinarith [norm_nonneg wperp, norm_nonneg (z0.1 - w.1)]
  have hwperp_le1 : ‖wperp‖ ≤ 1 := by
    have hsq : ‖wperp‖ ^ 2 = 1 - (inner ℝ z0.1 w.1) ^ 2 := by
      dsimp [wperp]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sphere_val w,
        norm_sphere_val z0, one_pow, mul_one, inner_smul_right, real_inner_comm z0.1 w.1]
      ring
    nlinarith [sq_nonneg (inner ℝ z0.1 w.1), norm_nonneg wperp]
  let q : E d → E d := fun y' => householderCLM z0 y' wperp
  let F1 : E d → ℝ → ℝ := fun y' τ => fderiv ℝ φ ((1 - τ * tw) • unitProj y') (unitProj y')
  let F2 : E d → ℝ → ℝ := fun y' τ => (1 - τ) *
    (fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj y' + τ • q y') (q y') (q y') +
     fderiv ℝ (fderiv ℝ φ) ((1 - tw) • unitProj y' - τ • q y') (q y') (q y'))
  have hT1 := K_near_term1_bound hCfr1 hr hr1 hB htw_nn htw_le z0 hCfr hφ hφ_b
  have hT2 := K_near_term2_bound hCfr1 hr hr1 hB htw_nn htw_le z0 hCfr hφ hφ_b wperp hwperp_norm hwperp_le1
  have hnum_eq : ∀ y' ∈ s,
      2 * φ (unitProj y') - φ (householderCLM z0 y' w.1) - φ (householderCLM z0 y' (axisRefl z0 w.1)) =
        2 * tw * (∫ τ in Ioc (0 : ℝ) 1, F1 y' τ) - ∫ τ in Ioc (0 : ℝ) 1, F2 y' τ := by
    intro y' hy'
    have hw1 : w.1 = (1 - tw) • z0.1 + wperp := by dsimp [wperp]; rw [htw_eq]; abel
    have hw2 : axisRefl z0 w.1 = (1 - tw) • z0.1 - wperp := by
      rw [axisRefl_apply]; dsimp [wperp]; rw [htw_eq]; module
    have hH1 : householderCLM z0 y' w.1 = (1 - tw) • unitProj y' + q y' := by
      rw [hw1, map_add, map_smul, householderCLM_z0 z0 (hs_sub hy')]
    have hH2 : householderCLM z0 y' (axisRefl z0 w.1) = (1 - tw) • unitProj y' - q y' := by
      rw [hw2, map_sub, map_smul, householderCLM_z0 z0 (hs_sub hy')]
    rw [hH1, hH2, ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    exact exact_symm_diff_integral hφ2 (unitProj y') (q y') tw
  have hK_eq_s : EqOn (fun y' => K_near d z0 φ y' w)
      (fun y' => (‖z0.1 - w.1‖ ^ (d + 1))⁻¹ *
        (2 * tw * (∫ τ in Ioc (0 : ℝ) 1, F1 y' τ) - ∫ τ in Ioc (0 : ℝ) 1, F2 y' τ)) s := by
    intro y' hy'
    dsimp only
    unfold K_near
    rw [div_eq_inv_mul, hnum_eq y' hy']
  have hI1_cd : ContDiffAt ℝ 2 (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F1 y' τ) y :=
    hT1.1.contDiffAt (hs_open.mem_nhds hy)
  have hI2_cd : ContDiffAt ℝ 2 (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F2 y' τ) y :=
    hT2.1.contDiffAt (hs_open.mem_nhds hy)
  have hI1_bd := hT1.2 y hy k hk
  have hI2_bd := hT2.2 y hy k hk
  have hiter_eq : iteratedFDeriv ℝ k (fun y' => K_near d z0 φ y' w) y =
      iteratedFDeriv ℝ k (fun y' => (‖z0.1 - w.1‖ ^ (d + 1))⁻¹ *
        (2 * tw * (∫ τ in Ioc (0 : ℝ) 1, F1 y' τ) - ∫ τ in Ioc (0 : ℝ) 1, F2 y' τ)) y := by
    rw [← iteratedFDerivWithin_of_isOpen k hs_open hy, ← iteratedFDerivWithin_of_isOpen k hs_open hy]
    exact iteratedFDerivWithin_congr hK_eq_s hy k
  rw [hiter_eq, iteratedFDeriv_const_mul_apply_le hk _ ((contDiffAt_const.mul hI1_cd).sub hI2_cd),
    iteratedFDeriv_sub_apply_le hk (contDiffAt_const.mul hI1_cd) hI2_cd,
    iteratedFDeriv_const_mul_apply_le hk (2 * tw) hI1_cd, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos (pow_pos hdist_pos (d + 1))]
  have htri := norm_sub_le ((2 * tw) • iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F1 y' τ) y)
    (iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F2 y' τ) y)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * tw)] at htri
  have h2tw : 2 * tw = ‖z0.1 - w.1‖ ^ 2 := by dsimp [tw]; ring
  have hr_mono : r ^ (-(k : ℤ) - 1) ≤ r ^ (-(k : ℤ) - 2) := by
    have hm' := zpow_neg_mono hr hr1 (show k + 1 ≤ k + 2 by omega)
    rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega,
      show -((k + 2 : ℕ) : ℤ) = -(k : ℤ) - 2 by omega] at hm'
    exact hm'
  have hCfr3 : C_fr ^ 3 ≤ C_fr ^ 4 := pow_le_pow_right₀ hCfr1 (by omega)
  have hterm1 : 2 * tw * ‖iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F1 y' τ) y‖ ≤
      12 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) * ‖z0.1 - w.1‖ ^ 2 := by
    rw [h2tw]
    have h1 : ‖iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F1 y' τ) y‖ ≤
        12 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) := by
      calc _ ≤ 12 * C_fr ^ 3 * B * r ^ (-(k : ℤ) - 1) := hI1_bd
        _ ≤ 12 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) := by
            have hnn2 : 0 ≤ 12 * C_fr ^ 4 * B := by positivity
            exact mul_le_mul (by nlinarith) hr_mono (zpow_nonneg hr.le _) hnn2
    calc ‖z0.1 - w.1‖ ^ 2 * ‖iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F1 y' τ) y‖
        ≤ ‖z0.1 - w.1‖ ^ 2 * (12 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 12 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) * ‖z0.1 - w.1‖ ^ 2 := by ring
  have hnum_le : ‖(2 * tw) • iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F1 y' τ) y -
      iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F2 y' τ) y‖ ≤
      400 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) * ‖z0.1 - w.1‖ ^ 2 := by
    have hnn : 0 ≤ C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) * ‖z0.1 - w.1‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hr.le _)) (sq_nonneg _)
    linarith
  have hpow_rew : (‖z0.1 - w.1‖ ^ (d + 1))⁻¹ * ‖z0.1 - w.1‖ ^ 2 = ‖z0.1 - w.1‖ ^ (-((d : ℝ) - 1)) := by
    rw [← div_eq_inv_mul, ← Real.rpow_natCast ‖z0.1 - w.1‖ 2,
      ← Real.rpow_natCast ‖z0.1 - w.1‖ (d + 1), ← Real.rpow_sub hdist_pos]
    congr 1; push_cast; ring
  calc (‖z0.1 - w.1‖ ^ (d + 1))⁻¹ *
        ‖(2 * tw) • iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F1 y' τ) y -
          iteratedFDeriv ℝ k (fun y' => ∫ τ in Ioc (0 : ℝ) 1, F2 y' τ) y‖
      ≤ (‖z0.1 - w.1‖ ^ (d + 1))⁻¹ * (400 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) * ‖z0.1 - w.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr (pow_nonneg hdist_pos.le _))
    _ = 400 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) * ((‖z0.1 - w.1‖ ^ (d + 1))⁻¹ * ‖z0.1 - w.1‖ ^ 2) := by ring
    _ = 400 * C_fr ^ 4 * B * r ^ (-(k : ℤ) - 2) * ‖z0.1 - w.1‖ ^ (-((d : ℝ) - 1)) := by rw [hpow_rew]

/-- Smoothness and C^2 derivative bounds on `G_near d z0 φ` on `Metric.ball z0.1 (1 / 4)`. -/
theorem G_near_contDiffOn_and_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_near : ℝ, 0 < C_near ∧
      ∀ (z0 : Sphere d) {r B : ℝ}, 0 < r → r ≤ 1 / 8 → 0 ≤ B →
        ∀ {φ : E d → ℝ}, ContDiff ℝ 4 φ →
          (∀ j ≤ 4, ∀ x : E d, ‖iteratedFDeriv ℝ j φ x‖ ≤ B * r ^ (-(j : ℤ))) →
          ContDiffOn ℝ 2 (G_near d z0 φ) (Metric.ball z0.1 (1 / 4)) ∧
          ∀ y ∈ Metric.ball z0.1 (1 / 4), ∀ k ≤ 2,
            ‖iteratedFDeriv ℝ k (G_near d z0 φ) y‖ ≤ C_near * B * r ^ (-(k : ℤ) - 1) := by
  obtain ⟨C_fr, hCfr1, hCfr⟩ := exists_frame_C2_bounds d
  have hCfr_pos : 0 < C_fr := lt_of_lt_of_le zero_lt_one hCfr1
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  let C_lg : ℝ := 24 * C_fr ^ 2
  let C_sm : ℝ := 400 * C_fr ^ 4
  let C_near : ℝ := 2 * C_fr ^ 2 + (2 / ((d : ℝ) - 1)) * (C_sm + C_lg) / capA d 2 + 1
  refine ⟨C_near, by positivity, fun z0 r B hr hr18 hB φ hφ hφ_b => ?_⟩
  have hr1 : r ≤ 1 := by linarith
  let s : Set (E d) := Metric.ball z0.1 (1 / 4)
  have hs_open : IsOpen s := Metric.isOpen_ball
  have hs_sub : s ⊆ Metric.ball z0.1 (1 / 2) := Metric.ball_subset_ball (by norm_num)
  have hu_cd : ContDiffOn ℝ 2 (unitProj (d := d)) s :=
    ((contDiffOn_unitProj z0).of_le (by simp)).mono hs_sub
  have hh_cd : ContDiffOn ℝ 2 (householderCLM z0) s :=
    ((contDiffOn_householderCLM z0).of_le (by simp)).mono hs_sub
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by norm_num)
  have hφu_cd : ContDiffOn ℝ 2 (fun y => φ (unitProj y)) s := hφ2.comp_contDiffOn hu_cd
  have hφu_bd : ∀ y ∈ s, ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (fun y => φ (unitProj y)) y‖ ≤ 2 * C_fr ^ 2 * B * r ^ (-(k : ℤ)) := by
    intro y hy k hk
    have h1 := norm_iteratedFDeriv_comp_C2 hs_open hφ2 hu_cd hy hk
      (C := B * r ^ (-(k : ℤ))) (D := C_fr)
      (fun i hi => le_trans (hφ_b i (by omega) _) (mul_le_mul_of_nonneg_left (zpow_neg_mono hr hr1 hi) hB))
      (fun i h1i _ => le_trans ((hCfr z0 y hy).1 i (by omega))
        (by have : C_fr ^ 1 ≤ C_fr ^ i := pow_le_pow_right₀ hCfr1 h1i; simpa using this))
    have hfac : (k.factorial : ℝ) ≤ 2 := by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    have hDpow : C_fr ^ k ≤ C_fr ^ 2 := pow_le_pow_right₀ hCfr1 hk
    have hBnn : 0 ≤ B * r ^ (-(k : ℤ)) := mul_nonneg hB (zpow_nonneg hr.le _)
    calc ‖iteratedFDeriv ℝ k (fun y => φ (unitProj y)) y‖
        ≤ (k.factorial : ℝ) * (B * r ^ (-(k : ℤ))) * C_fr ^ k := h1
      _ ≤ 2 * (B * r ^ (-(k : ℤ))) * C_fr ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac hBnn) hDpow (pow_nonneg hCfr_pos.le _) (by positivity)
      _ = 2 * C_fr ^ 2 * B * r ^ (-(k : ℤ)) := by ring
  have hφh_bd : ∀ v : E d, ‖v‖ = 1 →
      ContDiffOn ℝ 2 (fun y => φ (householderCLM z0 y v)) s ∧
      ∀ y ∈ s, ∀ k ≤ 2,
        ‖iteratedFDeriv ℝ k (fun y => φ (householderCLM z0 y v)) y‖ ≤ 2 * C_fr ^ 2 * B * r ^ (-(k : ℤ)) :=
    fun v hv => phi_householder_C2_bound hCfr1 hr hr1 hB z0 (hCfr z0) hφ hφ_b v hv
  have hK_cd : ∀ w : Sphere d, ContDiffOn ℝ 2 (fun y => K_near d z0 φ y w) s := fun w => by
    unfold K_near
    have h1 : ContDiffOn ℝ 2 (fun y => (2 : ℝ) * φ (unitProj y)) s := contDiffOn_const.mul hφu_cd
    have h2 := (hφh_bd w.1 (norm_sphere_val w)).1
    have h3 := (hφh_bd (axisRefl z0 w.1) (by rw [(axisRefl z0).norm_map, norm_sphere_val w])).1
    exact ((h1.sub h2).sub h3).div_const _
  have hK_large : ∀ w : Sphere d, w ≠ z0 → ∀ y ∈ s, ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (fun y => K_near d z0 φ y w) y‖ ≤
        C_lg * B * r ^ (-(k : ℤ)) / ‖z0.1 - w.1‖ ^ (d + 1) := by
    intro w hw y hy k hk
    have hdist_pos : 0 < ‖z0.1 - w.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hw (Subtype.ext h.symm)))
    have hdiv : (fun y => K_near d z0 φ y w) =
        fun y => (‖z0.1 - w.1‖ ^ (d + 1))⁻¹ *
          ((2 * φ (unitProj y) - φ (householderCLM z0 y w.1)) -
            φ (householderCLM z0 y (axisRefl z0 w.1))) := by
      funext y'; simp only [K_near, div_eq_inv_mul]
    have hsub1 : ContDiffAt ℝ 2 (fun y => 2 * φ (unitProj y) - φ (householderCLM z0 y w.1)) y :=
      ((contDiffOn_const.mul hφu_cd).sub (hφh_bd w.1 (norm_sphere_val w)).1).contDiffAt (hs_open.mem_nhds hy)
    have hsub2 : ContDiffAt ℝ 2 (fun y => φ (householderCLM z0 y (axisRefl z0 w.1))) y :=
      (hφh_bd (axisRefl z0 w.1) (by rw [(axisRefl z0).norm_map, norm_sphere_val w])).1.contDiffAt
        (hs_open.mem_nhds hy)
    have hmul_cd : ContDiffAt ℝ 2 (fun y => 2 * φ (unitProj y)) y :=
      (contDiffOn_const.mul hφu_cd).contDiffAt (hs_open.mem_nhds hy)
    have hw_cd : ContDiffAt ℝ 2 (fun y => φ (householderCLM z0 y w.1)) y :=
      (hφh_bd w.1 (norm_sphere_val w)).1.contDiffAt (hs_open.mem_nhds hy)
    rw [hdiv, iteratedFDeriv_const_mul_apply_le hk _ (hsub1.sub hsub2),
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hdist_pos (d + 1)), ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hdist_pos.le _)
    rw [iteratedFDeriv_sub_apply_le hk hsub1 hsub2, iteratedFDeriv_sub_apply_le hk hmul_cd hw_cd,
      iteratedFDeriv_const_mul_apply_le hk 2 (hφu_cd.contDiffAt (hs_open.mem_nhds hy))]
    have ht1 := norm_sub_le ((2 : ℝ) • iteratedFDeriv ℝ k (fun y => φ (unitProj y)) y -
      iteratedFDeriv ℝ k (fun y => φ (householderCLM z0 y w.1)) y)
      (iteratedFDeriv ℝ k (fun y => φ (householderCLM z0 y (axisRefl z0 w.1))) y)
    have ht2 := norm_sub_le ((2 : ℝ) • iteratedFDeriv ℝ k (fun y => φ (unitProj y)) y)
      (iteratedFDeriv ℝ k (fun y => φ (householderCLM z0 y w.1)) y)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos] at ht2
    have hb1 := hφu_bd y hy k hk
    have hb2 := (hφh_bd w.1 (norm_sphere_val w)).2 y hy k hk
    have hb3 := (hφh_bd (axisRefl z0 w.1) (by rw [(axisRefl z0).norm_map, norm_sphere_val w])).2 y hy k hk
    have hBnn : 0 ≤ B * r ^ (-(k : ℤ)) := mul_nonneg hB (zpow_nonneg hr.le _)
    dsimp [C_lg]
    nlinarith [sq_nonneg C_fr]
  have hK_small : ∀ w : Sphere d, w ≠ z0 → ∀ y ∈ s, ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k (fun y => K_near d z0 φ y w) y‖ ≤
        C_sm * B * r ^ (-(k : ℤ) - 2) * ‖z0.1 - w.1‖ ^ (-((d : ℝ) - 1)) :=
    fun w hw _ hy _ hk => K_near_small_bound hCfr1 hr hr1 hB z0 (hCfr z0) hφ hφ_b w hw hy hk
  -- Now apply `hasFTaylorSeriesUpToOn_integral_of_le_bound` to `w ↦ K_near d z0 φ y w` over `Sphere d`!
  let boundW : ℕ → Sphere d → ℝ := fun j w =>
    if ‖z0.1 - w.1‖ ≤ r then C_sm * B * r ^ (-(j : ℤ) - 2) * ‖z0.1 - w.1‖ ^ (-((d : ℝ) - 1))
    else C_lg * B * r ^ (-(j : ℤ)) / ‖z0.1 - w.1‖ ^ (d + 1)
  have hboundW_int : ∀ j ≤ 2, Integrable (boundW j) (σ d) ∧
      ∫ w : Sphere d, boundW j w ∂(σ d) ≤ ((C_sm + C_lg) / capA d 2) * B * r ^ (-(j : ℤ) - 1) := by
    intro j hj
    let g_j : ℝ → ℝ := fun t =>
      if t ≤ r then C_sm * B * r ^ (-(j : ℤ) - 2) * t ^ (-((d : ℝ) - 1))
      else C_lg * B * r ^ (-(j : ℤ)) * t ^ (-((d : ℝ) + 1))
    have hgj_nn : ∀ t, 0 < t → 0 ≤ g_j t := fun t ht => by
      dsimp [g_j]
      split_ifs
      · exact mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hr.le _)) (Real.rpow_nonneg ht.le _)
      · exact mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hr.le _)) (Real.rpow_nonneg ht.le _)
    have hbw_nn : ∀ w : Sphere d, 0 ≤ boundW j w := fun w => by
      dsimp [boundW]
      split_ifs
      · exact mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hr.le _)) (Real.rpow_nonneg (norm_nonneg _) _)
      · exact div_nonneg (mul_nonneg (by positivity) (zpow_nonneg hr.le _)) (pow_nonneg (norm_nonneg _) _)
    have hbw_ae : ∀ᵐ w ∂(σ d), boundW j w = g_j ‖w.1 - z0.1‖ := by
      filter_upwards [ae_dist_mem_Ioo hd z0] with w hw
      dsimp [boundW, g_j]
      rw [norm_sub_rev z0.1 w.1]
      split_ifs with hle
      · rfl
      · rw [div_eq_mul_inv, ← Real.rpow_natCast ‖w.1 - z0.1‖ (d + 1), ← Real.rpow_neg hw.1.le]
        congr 2; push_cast; ring
    have hlin_le : ∫⁻ w : Sphere d, ENNReal.ofReal (boundW j w) ∂(σ d) ≤
        ENNReal.ofReal (((C_sm + C_lg) / capA d 2) * B * r ^ (-(j : ℤ) - 1)) := by
      rw [lintegral_congr_ae (hbw_ae.mono fun w hw => by rw [hw])]
      rw [lintegral_zonal_dist hd z0 (fun t => ENNReal.ofReal (g_j t))
        (ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)))]
      have hdom_t : ∀ t ∈ Ioo (0 : ℝ) 2,
          ENNReal.ofReal (g_j t) * ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
          (Iic r).indicator (fun _ => ENNReal.ofReal (C_sm * B * r ^ (-(j : ℤ) - 2))) t +
          (Ioi r).indicator (fun t => ENNReal.ofReal (C_lg * B * r ^ (-(j : ℤ)) * t ^ (-2 : ℝ))) t := by
        intro t ht
        have hw : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
          Real.rpow_le_one (by nlinarith [ht.1, ht.2]) (by nlinarith [sq_nonneg t]) (by linarith)
        rw [← ENNReal.ofReal_mul (hgj_nn t ht.1)]
        by_cases htr : t ≤ r
        · simp only [Set.indicator, mem_Iic, htr, ↓reduceIte, mem_Ioi, not_lt.mpr htr, add_zero]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [g_j]; simp only [htr, ↓reduceIte]
          have hcancel : t ^ (-((d : ℝ) - 1)) * t ^ (d - 1) = 1 := by
            rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht.1, Nat.cast_sub (by omega : 1 ≤ d)]; simp
          calc C_sm * B * r ^ (-(j : ℤ) - 2) * t ^ (-((d : ℝ) - 1)) *
                (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
              = C_sm * B * r ^ (-(j : ℤ) - 2) * (t ^ (-((d : ℝ) - 1)) * t ^ (d - 1)) *
                (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) := by ring
            _ ≤ C_sm * B * r ^ (-(j : ℤ) - 2) := by
                rw [hcancel, mul_one]
                exact mul_le_of_le_one_right (mul_nonneg (by positivity) (zpow_nonneg hr.le _)) hw
        · have hgt : r < t := lt_of_not_ge htr
          simp only [Set.indicator, mem_Iic, htr, ↓reduceIte, mem_Ioi, hgt, zero_add]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [g_j]; simp only [htr, ↓reduceIte]
          have hcancel : t ^ (-((d : ℝ) + 1)) * t ^ (d - 1) = t ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht.1, Nat.cast_sub (by omega : 1 ≤ d)]
            congr 1; push_cast; ring
          calc C_lg * B * r ^ (-(j : ℤ)) * t ^ (-((d : ℝ) + 1)) *
                (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2))
              = C_lg * B * r ^ (-(j : ℤ)) * (t ^ (-((d : ℝ) + 1)) * t ^ (d - 1)) *
                (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) := by ring
            _ ≤ C_lg * B * r ^ (-(j : ℤ)) * t ^ (-2 : ℝ) := by
                rw [hcancel]
                exact mul_le_of_le_one_right
                  (mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hr.le _)) (Real.rpow_nonneg ht.1.le _)) hw
      have hsplit_le : ∫⁻ t in Ioo (0 : ℝ) 2, ENNReal.ofReal (g_j t) *
          ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
          ENNReal.ofReal (C_sm * B * r ^ (-(j : ℤ) - 1)) + ENNReal.ofReal (C_lg * B * r ^ (-(j : ℤ) - 1)) := by
        refine le_trans (setLIntegral_mono' measurableSet_Ioo hdom_t) ?_
        rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic)]
        refine add_le_add ?_ ?_
        · rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, setLIntegral_const]
          have hvol : volume (Iic r ∩ Ioo (0 : ℝ) 2) ≤ ENNReal.ofReal r := by
            refine le_trans (measure_mono (fun t ⟨ht1, ht2⟩ => show t ∈ Ioc 0 r from ⟨ht2.1, ht1⟩)) ?_
            rw [Real.volume_Ioc, sub_zero]
          refine le_trans (mul_le_mul_right hvol _) ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (zpow_nonneg hr.le _))]
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          rw [mul_assoc, ← zpow_add_one₀ hr.ne']; congr 2; omega
        · rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
          refine le_trans (lintegral_mono_set (fun t ⟨ht1, ht2⟩ => show t ∈ Ioc r 2 from ⟨ht1, ht2.2.le⟩)) ?_
          have hcont_t2 : ContinuousOn (fun t : ℝ => C_lg * B * r ^ (-(j : ℤ)) * t ^ (-2 : ℝ)) (Icc r 2) :=
            continuousOn_const.mul (fun t ht => ContinuousAt.continuousWithinAt
              (Real.continuousAt_rpow_const t (-2 : ℝ) (Or.inl (lt_of_lt_of_le hr ht.1).ne')))
          have hint_t2 : IntegrableOn (fun t : ℝ => C_lg * B * r ^ (-(j : ℤ)) * t ^ (-2 : ℝ)) (Ioc r 2) volume :=
            hcont_t2.integrableOn_Icc.mono_set Ioc_subset_Icc_self
          rw [← ofReal_integral_eq_lintegral_ofReal hint_t2 (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact mul_nonneg (mul_nonneg (by positivity) (zpow_nonneg hr.le _)) (Real.rpow_nonneg (lt_trans hr ht.1).le _))]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← intervalIntegral.integral_of_le (by linarith : r ≤ 2), intervalIntegral.integral_const_mul]
          have hftc : ∫ t in r..2, t ^ (-2 : ℝ) = r⁻¹ - 2⁻¹ := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => -s⁻¹)
              (fun t ht => by
                rw [uIcc_of_le (by linarith : r ≤ 2)] at ht
                have htpos : 0 < t := lt_of_lt_of_le hr ht.1
                have h1 := (hasDerivAt_inv htpos.ne').neg
                convert h1 using 1
                rw [neg_neg, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast])
              (by
                have hcont : ContinuousOn (fun t : ℝ => t ^ (-2 : ℝ)) (uIcc r 2) := by
                  rw [uIcc_of_le (by linarith : r ≤ 2)]
                  exact fun t ht => ContinuousAt.continuousWithinAt
                    (Real.continuousAt_rpow_const t (-2 : ℝ) (Or.inl (lt_of_lt_of_le hr ht.1).ne'))
                exact hcont.intervalIntegrable)]
            ring
          rw [hftc]
          have hrz : r ^ (-(j : ℤ)) * r⁻¹ = r ^ (-(j : ℤ) - 1) := by
            rw [← zpow_neg_one r, ← zpow_add₀ hr.ne', sub_eq_add_neg]
          have hnn : 0 ≤ C_lg * B * r ^ (-(j : ℤ)) := mul_nonneg (by positivity) (zpow_nonneg hr.le _)
          calc C_lg * B * r ^ (-(j : ℤ)) * (r⁻¹ - 2⁻¹)
              ≤ C_lg * B * r ^ (-(j : ℤ)) * r⁻¹ := mul_le_mul_of_nonneg_left (by linarith) hnn
            _ = C_lg * B * r ^ (-(j : ℤ) - 1) := by rw [mul_assoc, hrz]
      refine le_trans (mul_le_mul_right hsplit_le _) ?_
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (zpow_nonneg hr.le _))
        (mul_nonneg (by positivity) (zpow_nonneg hr.le _)),
        ← ENNReal.ofReal_inv_of_pos hcap_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hcap_pos.le)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    have hmeas_bw : Measurable (boundW j) :=
      Measurable.ite (isClosed_le (continuous_const.sub continuous_subtype_val).norm continuous_const).measurableSet
        (by fun_prop) (by fun_prop)
    have hint_bw : Integrable (boundW j) (σ d) := by
      refine ⟨hmeas_bw.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : ∫⁻ w : Sphere d, ‖boundW j w‖ₑ ∂(σ d) = ∫⁻ w : Sphere d, ENNReal.ofReal (boundW j w) ∂(σ d) :=
        lintegral_congr fun w => Real.eNorm_eq_ofReal (hbw_nn w)
      rw [heq]; exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top
    refine ⟨hint_bw, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hbw_nn) hmeas_bw.aestronglyMeasurable]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (zpow_nonneg hr.le _))] at hto
  -- Hoist measurability of `w ↦ iteratedFDerivWithin ℝ j (K_near · w) s y` so both `hInt_ft` and `hInt_bd` use it
  have hK_aem : ∀ y ∈ s, ∀ j ≤ 2,
      AEStronglyMeasurable (fun w : Sphere d =>
        iteratedFDerivWithin ℝ j (fun z => K_near d z0 φ z w) s y) (σ d) := by
    intro y hy j hj2
    let N_fn : E d × E d → ℝ := fun p =>
      2 * φ (unitProj p.1) - φ (householderCLM z0 p.1 p.2) - φ (householderCLM z0 p.1 (axisRefl z0 p.2))
    have hK_unc : ContDiffOn ℝ 2 N_fn (s ×ˢ univ) := by
      have hfst : MapsTo Prod.fst (s ×ˢ (univ : Set (E d))) s := fun _ hp => hp.1
      have h1 : ContDiffOn ℝ 2 (fun p : E d × E d => 2 * φ (unitProj p.1)) (s ×ˢ univ) :=
        (contDiffOn_const.mul hφu_cd).comp contDiffOn_fst hfst
      have h2 : ContDiffOn ℝ 2 (fun p : E d × E d => φ (householderCLM z0 p.1 p.2)) (s ×ˢ univ) :=
        hφ2.comp_contDiffOn ((hh_cd.comp contDiffOn_fst hfst).clm_apply contDiffOn_snd)
      have h3 : ContDiffOn ℝ 2 (fun p : E d × E d => φ (householderCLM z0 p.1 (axisRefl z0 p.2))) (s ×ˢ univ) :=
        hφ2.comp_contDiffOn ((hh_cd.comp contDiffOn_fst hfst).clm_apply
          ((axisRefl z0).toContinuousLinearEquiv.contDiff.comp_contDiffOn contDiffOn_snd))
      exact (h1.sub h2).sub h3
    have hcont_num : Continuous (fun w : Sphere d =>
        iteratedFDeriv ℝ j (fun z => N_fn (z, w.1)) y) := by
      have hc : Continuous (fun w : Sphere d => iteratedFDerivWithin ℝ j (fun z => N_fn (z, w.1)) s y) :=
        (continuous_iteratedFDeriv_slice hs_open hK_unc hy hj2).comp continuous_subtype_val
      exact hc.congr fun w => iteratedFDerivWithin_of_isOpen j hs_open hy
    have hopen_ne : IsOpen {w : Sphere d | w ≠ z0} := isOpen_ne
    have hcont_ne : ContinuousOn (fun w : Sphere d =>
        (‖z0.1 - w.1‖ ^ (d + 1))⁻¹ • iteratedFDeriv ℝ j (fun z => N_fn (z, w.1)) y)
        {w : Sphere d | w ≠ z0} := by
      have hinv : ContinuousOn (fun w : Sphere d => (‖z0.1 - w.1‖ ^ (d + 1))⁻¹) {w : Sphere d | w ≠ z0} :=
        (((continuous_const.sub continuous_subtype_val).norm.pow (d + 1)).continuousOn).inv₀ fun w hw =>
          pow_ne_zero (d + 1) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hw (Subtype.ext h.symm))))
      exact hinv.smul hcont_num.continuousOn
    have hae_ne : ∀ᵐ w ∂(σ d), w ∈ ({w : Sphere d | w ≠ z0} : Set (Sphere d)) :=
      (ae_dist_mem_Ioo hd z0).mono fun w hw h => by subst h; simp at hw
    have haesm_ne : AEStronglyMeasurable (fun w : Sphere d =>
        (‖z0.1 - w.1‖ ^ (d + 1))⁻¹ • iteratedFDeriv ℝ j (fun z => N_fn (z, w.1)) y) (σ d) := by
      have hrest := hcont_ne.aestronglyMeasurable (μ := σ d) hopen_ne.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem hae_ne] at hrest
    refine haesm_ne.congr ?_
    filter_upwards [ae_dist_mem_Ioo hd z0] with w _
    rw [iteratedFDerivWithin_of_isOpen j hs_open hy]
    have hN_cd : ContDiffAt ℝ 2 (fun z => N_fn (z, w.1)) y := by
      have h1 : ContDiffOn ℝ 2 (fun z => N_fn (z, w.1)) s :=
        ((contDiffOn_const.mul hφu_cd).sub (hφh_bd w.1 (norm_sphere_val w)).1).sub
          (hφh_bd (axisRefl z0 w.1) (by rw [(axisRefl z0).norm_map, norm_sphere_val w])).1
      exact h1.contDiffAt (hs_open.mem_nhds hy)
    have hdiv : (fun z => K_near d z0 φ z w) = fun z => (‖z0.1 - w.1‖ ^ (d + 1))⁻¹ * N_fn (z, w.1) := by
      funext z; simp only [K_near, N_fn, div_eq_inv_mul]
    rw [hdiv, iteratedFDeriv_const_mul_apply_le hj2 _ hN_cd]
  have hK_ae_bd : ∀ᵐ w ∂(σ d), ∀ y ∈ s, ∀ j ≤ 2,
      ‖iteratedFDerivWithin ℝ j (fun z => K_near d z0 φ z w) s y‖ ≤ boundW j w := by
    filter_upwards [ae_dist_mem_Ioo hd z0] with w hw
    have hne : w ≠ z0 := fun h => by subst h; simp at hw
    intro y hy j hj2
    rw [iteratedFDerivWithin_of_isOpen j hs_open hy]
    dsimp [boundW]
    split_ifs
    · exact hK_small w hne y hy j hj2
    · exact hK_large w hne y hy j hj2
  -- Apply `hasFTaylorSeriesUpToOn_integral_of_le_bound` to `∫ w, K_near d z0 φ y w ∂(σ d)`!
  have hInt_ft : HasFTaylorSeriesUpToOn 2
      (fun y => ∫ w : Sphere d, K_near d z0 φ y w ∂(σ d))
      (fun y j => ∫ w : Sphere d, iteratedFDerivWithin ℝ j (fun z => K_near d z0 φ z w) s y ∂(σ d)) s := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound hs_open (bound := boundW)
      (fun y hy j hj => hK_aem y hy j (by exact_mod_cast hj))
      (hK_ae_bd.mono fun w hw y hy j hj => hw y hy j (by exact_mod_cast hj))
      (fun j hj => (hboundW_int j (by exact_mod_cast hj)).1)
      (Eventually.of_forall fun w => (hK_cd w).ftaylorSeriesWithin hs_open.uniqueDiffOn)
  -- Combine `φ ∘ unitProj` and `(2 / (d - 1)) * ∫ K_near`
  have hG_cd : ContDiffOn ℝ 2 (G_near d z0 φ) s :=
    hφu_cd.add (contDiffOn_const.mul hInt_ft.contDiffOn)
  refine ⟨hG_cd, fun y hy k hk => ?_⟩
  have hInt_bd : ‖iteratedFDeriv ℝ k (fun y' => ∫ w : Sphere d, K_near d z0 φ y' w ∂(σ d)) y‖ ≤
      ((C_sm + C_lg) / capA d 2) * B * r ^ (-(k : ℤ) - 1) := by
    have heq := hInt_ft.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hs_open.uniqueDiffOn hy
    rw [← iteratedFDerivWithin_of_isOpen k hs_open hy, ← heq]
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hint_lhs : Integrable (fun w : Sphere d =>
        ‖iteratedFDerivWithin ℝ k (fun z => K_near d z0 φ z w) s y‖) (σ d) :=
      (hboundW_int k hk).1.mono' (hK_aem y hy k hk).norm
        (hK_ae_bd.mono fun w hw => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact hw y hy k hk)
    exact le_trans (integral_mono_ae hint_lhs (hboundW_int k hk).1
      (hK_ae_bd.mono fun w hw => hw y hy k hk)) (hboundW_int k hk).2
  unfold G_near
  have h1_at : ContDiffAt ℝ 2 (fun y' => φ (unitProj y')) y := hφu_cd.contDiffAt (hs_open.mem_nhds hy)
  have h2_at : ContDiffAt ℝ 2 (fun y' => (2 / ((d : ℝ) - 1)) * ∫ w : Sphere d, K_near d z0 φ y' w ∂(σ d)) y :=
    (contDiffOn_const.mul hInt_ft.contDiffOn).contDiffAt (hs_open.mem_nhds hy)
  rw [iteratedFDeriv_add_apply_le hk h1_at h2_at,
    iteratedFDeriv_const_mul_apply_le hk _ (hInt_ft.contDiffOn.contDiffAt (hs_open.mem_nhds hy))]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hd1_pos)]
  have hmono_r : r ^ (-(k : ℤ)) ≤ r ^ (-(k : ℤ) - 1) := by
    have hm' := zpow_neg_mono hr hr1 (show k ≤ k + 1 by omega)
    rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 by omega] at hm'
    exact hm'
  have hterm1 : ‖iteratedFDeriv ℝ k (fun y' => φ (unitProj y')) y‖ ≤
      2 * C_fr ^ 2 * B * r ^ (-(k : ℤ) - 1) :=
    le_trans (hφu_bd y hy k hk) (mul_le_mul_of_nonneg_left hmono_r (by positivity))
  have hterm2 := mul_le_mul_of_nonneg_left hInt_bd (div_nonneg two_pos.le hd1_pos.le)
  have hBnn : 0 ≤ B * r ^ (-(k : ℤ) - 1) := mul_nonneg hB (zpow_nonneg hr.le _)
  have hrew : (2 * C_fr ^ 2 + 2 / ((d : ℝ) - 1) * (C_sm + C_lg) / capA d 2) * (B * r ^ (-(k : ℤ) - 1)) =
      2 * C_fr ^ 2 * B * r ^ (-(k : ℤ) - 1) +
      2 / ((d : ℝ) - 1) * ((C_sm + C_lg) / capA d 2 * B * r ^ (-(k : ℤ) - 1)) := by ring
  have hrew2 : C_near * B * r ^ (-(k : ℤ) - 1) =
      (2 * C_fr ^ 2 + 2 / ((d : ℝ) - 1) * (C_sm + C_lg) / capA d 2) * (B * r ^ (-(k : ℤ) - 1)) +
      B * r ^ (-(k : ℤ) - 1) := by dsimp [C_near]; ring
  linarith

/-! ### Exact far extension `G_far` of `G_op` and C^2 bounds -/

/-- Smooth far kernel `v ↦ (inner v v)^(-(d+1)/2)` on `E d \ {0}`. -/
def farKern (d : ℕ) (v : E d) : ℝ :=
  (inner ℝ v v) ^ (-((d : ℝ) + 1) / 2)

lemma farKern_eq_inv_pow {d : ℕ} {v : E d} (hv : v ≠ 0) :
    farKern d v = (‖v‖ ^ (d + 1))⁻¹ := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  unfold farKern
  rw [real_inner_self_eq_norm_sq, ← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_mul hpos.le]
  have hexp : ((2 : ℕ) : ℝ) * (-((d : ℝ) + 1) / 2) = -(((d + 1 : ℕ) : ℝ)) := by push_cast; ring
  rw [hexp, Real.rpow_neg hpos.le, Real.rpow_natCast]

lemma farKern_smul {d : ℕ} {t : ℝ} (ht : 0 < t) (v : E d) :
    farKern d (t • v) = t ^ (-((d : ℝ) + 1)) * farKern d v := by
  unfold farKern
  rw [inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc, ← sq,
    Real.mul_rpow (sq_nonneg t) (real_inner_self_nonneg)]
  congr 1
  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
  congr 1; push_cast; ring

lemma contDiffOn_farKern (d : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (farKern d) {v : E d | v ≠ 0} := by
  intro v hv
  have hpos : 0 < inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hinner : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : E d => inner ℝ x x) v :=
    (contDiff_id.inner ℝ contDiff_id).contDiffAt
  exact (hinner.rpow_const_of_ne hpos.ne').contDiffWithinAt

/-- Scaling derivative bound on `farKern d` for `k ≤ 2` and `v ≠ 0`. -/
lemma exists_farKern_C2_bound (d : ℕ) :
    ∃ C_fk : ℝ, 0 < C_fk ∧
      ∀ v : E d, v ≠ 0 → ∀ k ≤ 2,
        ‖iteratedFDeriv ℝ k (farKern d) v‖ ≤ C_fk * ‖v‖ ^ (-(d : ℤ) - 1 - (k : ℤ)) := by
  have hopen : IsOpen {v : E d | v ≠ 0} := isOpen_ne
  have hsub : (Sphere d : Set (E d)) ⊆ {v : E d | v ≠ 0} := fun u hu h0 => by
    simp only [Sphere, Metric.mem_sphere, dist_zero_right] at hu
    rw [h0, norm_zero] at hu; norm_num at hu
  have hcomp : IsCompact (Sphere d : Set (E d)) := isCompact_sphere 0 1
  have hne : (Sphere d : Set (E d)).Nonempty := ⟨(e0 d).1, (e0 d).2⟩
  have hcont : ∀ k ≤ 2, ContinuousOn (fun u : E d => ‖iteratedFDeriv ℝ k (farKern d) u‖) (Sphere d) :=
    fun k _ => by
      have hc := ((contDiffOn_farKern d).continuousOn_iteratedFDerivWithin
        (by exact_mod_cast (le_top : (k : ℕ∞) ≤ (⊤ : ℕ∞))) hopen.uniqueDiffOn).mono hsub
      exact (hc.congr fun u hu => (iteratedFDerivWithin_of_isOpen k hopen (hsub hu)).symm).norm
  obtain ⟨u0, _, hu0⟩ := hcomp.exists_isMaxOn hne (hcont 0 (by omega))
  obtain ⟨u1, _, hu1⟩ := hcomp.exists_isMaxOn hne (hcont 1 (by omega))
  obtain ⟨u2, _, hu2⟩ := hcomp.exists_isMaxOn hne (hcont 2 (by omega))
  let C_fk : ℝ := max 1 (max ‖iteratedFDeriv ℝ 0 (farKern d) u0‖
    (max ‖iteratedFDeriv ℝ 1 (farKern d) u1‖ ‖iteratedFDeriv ℝ 2 (farKern d) u2‖))
  refine ⟨C_fk, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun v hv k hk => ?_⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := ‖v‖
  let u : E d := t⁻¹ • v
  have hu_mem : u ∈ Sphere d := by
    simp only [Sphere, Metric.mem_sphere, dist_zero_right, u, t, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hv_pos]
    exact inv_mul_cancel₀ hv_pos.ne'
  have htu : t • u = v := by dsimp [u, t]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  -- Compare `iteratedFDeriv ℝ k (fun x => farKern d (t • x)) u` two ways!
  let L : E d →L[ℝ] E d := t • ContinuousLinearMap.id ℝ (E d)
  have hcomp_eq : (fun x : E d => farKern d (L x)) = fun x => t ^ (-((d : ℝ) + 1)) * farKern d x := by
    funext x; exact farKern_smul hv_pos x
  have hL_pre : L ⁻¹' {x : E d | x ≠ 0} = {x : E d | x ≠ 0} := by
    ext x
    change t • x ≠ 0 ↔ x ≠ 0
    have ht_ne : t ≠ 0 := hv_pos.ne'
    simp [ht_ne]
  have hL_deriv : iteratedFDeriv ℝ k (fun x => farKern d (L x)) u =
      (t ^ k) • iteratedFDeriv ℝ k (farKern d) v := by
    have hfk2 : ContDiffOn ℝ 2 (farKern d) {x : E d | x ≠ 0} :=
      (contDiffOn_farKern d).of_le (by simp)
    have hcomp_w := L.iteratedFDerivWithin_comp_right hfk2
      hopen.uniqueDiffOn (by rw [hL_pre]; exact hopen.uniqueDiffOn)
      (x := u) (by show L u ≠ 0; change t • u ≠ 0; rw [htu]; exact hv) (i := k) (by exact_mod_cast hk)
    rw [hL_pre, iteratedFDerivWithin_of_isOpen k hopen (hsub hu_mem),
      iteratedFDerivWithin_of_isOpen k hopen (by show L u ≠ 0; change t • u ≠ 0; rw [htu]; exact hv)] at hcomp_w
    change iteratedFDeriv ℝ k (farKern d ∘ L) u = _
    rw [hcomp_w]
    ext m
    change (iteratedFDeriv ℝ k (farKern d) (t • u)) (fun i => t • m i) =
      t ^ k • (iteratedFDeriv ℝ k (farKern d) v) m
    rw [htu, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hR_deriv : iteratedFDeriv ℝ k (fun x => t ^ (-((d : ℝ) + 1)) * farKern d x) u =
      t ^ (-((d : ℝ) + 1)) • iteratedFDeriv ℝ k (farKern d) u :=
    iteratedFDeriv_const_mul_apply_le hk _ (((contDiffOn_farKern d).of_le (by simp)).contDiffAt
      (hopen.mem_nhds (hsub hu_mem)))
  have hnorm_eq : t ^ k * ‖iteratedFDeriv ℝ k (farKern d) v‖ =
      t ^ (-((d : ℝ) + 1)) * ‖iteratedFDeriv ℝ k (farKern d) u‖ := by
    have heq := congrArg norm (hL_deriv.symm.trans ((congrFun (congrArg (iteratedFDeriv ℝ k) hcomp_eq) u).trans hR_deriv))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (pow_pos hv_pos k), abs_of_pos (Real.rpow_pos_of_pos hv_pos _)] at heq
    exact heq
  have hu_le : ‖iteratedFDeriv ℝ k (farKern d) u‖ ≤ C_fk := by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact le_trans (hu0 hu_mem) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (hu1 hu_mem) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · exact le_trans (hu2 hu_mem) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hpow_z : t ^ (-((d : ℝ) + 1)) / t ^ k = ‖v‖ ^ (-(d : ℤ) - 1 - (k : ℤ)) := by
    dsimp [t]
    rw [← Real.rpow_natCast ‖v‖ k, ← Real.rpow_sub hv_pos, ← Real.rpow_intCast]
    congr 1; push_cast; ring
  have hsol : ‖iteratedFDeriv ℝ k (farKern d) v‖ =
      ‖v‖ ^ (-(d : ℤ) - 1 - (k : ℤ)) * ‖iteratedFDeriv ℝ k (farKern d) u‖ := by
    rw [← hpow_z, div_mul_eq_mul_div, eq_div_iff (pow_pos hv_pos k).ne', mul_comm, hnorm_eq]
  rw [hsol, mul_comm]
  exact mul_le_mul_of_nonneg_right hu_le (zpow_nonneg hv_pos.le _)

/-- Smooth far extension of `G_op d φ` away from `supp(φ)`. -/
def G_far (d : ℕ) (φ : E d → ℝ) (y : E d) : ℝ :=
  -(4 / ((d : ℝ) - 1)) * ∫ ζ : Sphere d, φ ζ.1 * farKern d (y - ζ.1) ∂(σ d)

/-- Smoothness, agreement with `G_op`, and C^2 derivative bounds on `G_far` in the far region. -/
theorem G_far_contDiffOn_and_bounds {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_far : ℝ, 0 < C_far ∧
      ∀ (z0 : Sphere d) {r ρ B : ℝ}, 0 < r → 4 * r ≤ ρ → 0 ≤ B →
        ∀ {φ : E d → ℝ}, Continuous φ →
          (∀ ζ : Sphere d, r < ‖ζ.1 - z0.1‖ → φ ζ.1 = 0) →
          (∀ ζ : Sphere d, |φ ζ.1| ≤ B) →
          ContDiffOn ℝ 2 (G_far d φ) {y : E d | ρ / 2 < ‖y - z0.1‖} ∧
          (∀ y : Sphere d, ρ / 2 < ‖y.1 - z0.1‖ → G_far d φ y.1 = G_op d φ y) ∧
          (∀ y : E d, ρ / 2 < ‖y - z0.1‖ → ∀ k ≤ 2,
            ‖iteratedFDeriv ℝ k (G_far d φ) y‖ ≤
              C_far * B * r ^ d * ρ ^ (-(d : ℤ) - 1 - (k : ℤ))) := by
  obtain ⟨C_fk, hCfk_pos, hCfk⟩ := exists_farKern_C2_bound d
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  let C_far : ℝ := (4 / ((d : ℝ) - 1)) * (C_fk * (4 : ℝ) ^ (d + 3)) / ((d : ℝ) * capA d 2) + 1
  refine ⟨C_far, by positivity, fun z0 r ρ B hr h4r hB φ hφ hsupp hBφ => ?_⟩
  have hρ_pos : 0 < ρ := by linarith
  let s : Set (E d) := {y : E d | ρ / 2 < ‖y - z0.1‖}
  have hs_open : IsOpen s := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
  -- Agreement with `G_op` on `S^d ∩ s`
  have hagree : ∀ y : Sphere d, ρ / 2 < ‖y.1 - z0.1‖ → G_far d φ y.1 = G_op d φ y := by
    intro y hy
    have hδ : 0 < ρ / 4 := by linarith
    have hsupp_y : ∀ ζ : Sphere d, ‖y.1 - ζ.1‖ < ρ / 4 → φ ζ.1 = 0 := fun ζ hζ => by
      refine hsupp ζ ?_
      have htri : ‖y.1 - z0.1‖ ≤ ‖y.1 - ζ.1‖ + ‖ζ.1 - z0.1‖ := by
        have := norm_add_le (y.1 - ζ.1) (ζ.1 - z0.1); rwa [sub_add_sub_cancel] at this
      linarith
    rw [G_op_eq_outside hd hφ hδ hsupp_y]
    unfold G_far
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    dsimp only
    by_cases hnear : ‖y.1 - ζ.1‖ < ρ / 4
    · rw [hsupp_y ζ hnear, zero_mul, zero_div]
    · have hne : y.1 - ζ.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [le_of_not_gt hnear])
      rw [farKern_eq_inv_pow hne, div_eq_mul_inv]
  -- Pointwise smoothness and derivative bound of `y ↦ φ ζ.1 * farKern d (y - ζ.1)` on `s`
  have hdist_far : ∀ y ∈ s, ∀ ζ : Sphere d, ‖ζ.1 - z0.1‖ ≤ r → ρ / 4 < ‖y - ζ.1‖ := fun y hy ζ hζ => by
    have htri : ‖y - z0.1‖ ≤ ‖y - ζ.1‖ + ‖ζ.1 - z0.1‖ := by
      have := norm_add_le (y - ζ.1) (ζ.1 - z0.1); rwa [sub_add_sub_cancel] at this
    have hy' : ρ / 2 < ‖y - z0.1‖ := hy
    linarith
  have hF_cd : ∀ ζ : Sphere d, ContDiffOn ℝ 2 (fun y => φ ζ.1 * farKern d (y - ζ.1)) s := fun ζ => by
    by_cases hζ : r < ‖ζ.1 - z0.1‖
    · have h0 : (fun y => φ ζ.1 * farKern d (y - ζ.1)) = fun _ => 0 := by funext y; rw [hsupp ζ hζ, zero_mul]
      rw [h0]; exact contDiffOn_const
    · have hζ' : ‖ζ.1 - z0.1‖ ≤ r := le_of_not_gt hζ
      refine contDiffOn_const.mul ?_
      have hfk2 : ContDiffOn ℝ 2 (farKern d) {x : E d | x ≠ 0} := (contDiffOn_farKern d).of_le (by simp)
      exact hfk2.comp (contDiffOn_id.sub contDiffOn_const)
        fun y hy => norm_ne_zero_iff.mp (by linarith [hdist_far y hy ζ hζ'])
  let capSet : Set (Sphere d) := {ζ : Sphere d | ‖ζ.1 - z0.1‖ ≤ r}
  have hcap_meas : MeasurableSet capSet :=
    isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
  let boundF : ℕ → Sphere d → ℝ := fun j ζ =>
    capSet.indicator (fun _ => C_fk * (4 : ℝ) ^ (d + 3) * B * ρ ^ (-(d : ℤ) - 1 - (j : ℤ))) ζ
  have hF_bd : ∀ ζ : Sphere d, ∀ y ∈ s, ∀ j ≤ 2,
      ‖iteratedFDeriv ℝ j (fun z => φ ζ.1 * farKern d (z - ζ.1)) y‖ ≤ boundF j ζ := by
    intro ζ y hy j hj
    by_cases hζ : r < ‖ζ.1 - z0.1‖
    · have h0 : (fun z => φ ζ.1 * farKern d (z - ζ.1)) = (0 : E d → ℝ) := by
        funext z; simp [hsupp ζ hζ]
      rw [h0, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      dsimp [boundF]; simp only [Set.indicator, capSet, mem_ofPred_eq, not_le.mpr hζ, ↓reduceIte, le_rfl]
    · have hζ' : ‖ζ.1 - z0.1‖ ≤ r := le_of_not_gt hζ
      have hdist : ρ / 4 < ‖y - ζ.1‖ := hdist_far y hy ζ hζ'
      have hne : y - ζ.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hfk2 : ContDiffOn ℝ 2 (farKern d) {x : E d | x ≠ 0} := (contDiffOn_farKern d).of_le (by simp)
      have hcd_sub : ContDiffAt ℝ 2 (fun z => farKern d (z - ζ.1)) y :=
        (hfk2.comp (contDiffOn_id.sub contDiffOn_const) fun z hz => by
          change z - ζ.1 ≠ 0; exact norm_ne_zero_iff.mp (by linarith [hdist_far z hz ζ hζ'])).contDiffAt (hs_open.mem_nhds hy)
      rw [iteratedFDeriv_const_mul_apply_le hj _ hcd_sub, norm_smul, Real.norm_eq_abs,
        iteratedFDeriv_comp_sub j ζ.1]
      dsimp [boundF]; simp only [Set.indicator, capSet, mem_ofPred_eq, hζ', ↓reduceIte]
      have hfk := hCfk (y - ζ.1) hne j hj
      have hexp_neg : ‖y - ζ.1‖ ^ (-(d : ℤ) - 1 - (j : ℤ)) ≤ (ρ / 4) ^ (-(d : ℤ) - 1 - (j : ℤ)) := by
        have hm : -(d : ℤ) - 1 - (j : ℤ) = -((d + 1 + j : ℕ) : ℤ) := by omega
        rw [hm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hdist.le _)
      have h4pow : (ρ / 4) ^ (-(d : ℤ) - 1 - (j : ℤ)) ≤ (4 : ℝ) ^ (d + 3) * ρ ^ (-(d : ℤ) - 1 - (j : ℤ)) := by
        have hm : -(d : ℤ) - 1 - (j : ℤ) = -((d + 1 + j : ℕ) : ℤ) := by omega
        rw [hm, div_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_inv_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
      calc |φ ζ.1| * ‖iteratedFDeriv ℝ j (farKern d) (y - ζ.1)‖
          ≤ B * (C_fk * ‖y - ζ.1‖ ^ (-(d : ℤ) - 1 - (j : ℤ))) :=
            mul_le_mul (hBφ ζ) hfk (norm_nonneg _) hB
        _ ≤ B * (C_fk * ((4 : ℝ) ^ (d + 3) * ρ ^ (-(d : ℤ) - 1 - (j : ℤ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans hexp_neg h4pow) hCfk_pos.le) hB
        _ = C_fk * (4 : ℝ) ^ (d + 3) * B * ρ ^ (-(d : ℤ) - 1 - (j : ℤ)) := by ring
  have hboundF_int : ∀ j ≤ 2, Integrable (boundF j) (σ d) ∧
      ∫ ζ : Sphere d, boundF j ζ ∂(σ d) ≤
        (C_fk * (4 : ℝ) ^ (d + 3) / ((d : ℝ) * capA d 2)) * B * r ^ d * ρ ^ (-(d : ℤ) - 1 - (j : ℤ)) := by
    intro j _
    refine ⟨(integrable_const _).indicator hcap_meas, ?_⟩
    rw [integral_indicator_const _ hcap_meas, smul_eq_mul]
    have hcap_le : (σ d).real capSet ≤ r ^ d / ((d : ℝ) * capA d 2) := by
      by_cases hr2 : r ≤ 2
      · rw [σ_closedCap hd z0 hr.le hr2]
        have hle := div_le_div_of_nonneg_right (capA_le_div hd hr.le hr2) hcap_pos.le
        simpa [div_div] using hle
      · have hr2' : 2 ≤ r := le_of_not_ge hr2
        have h1 : (σ d).real capSet ≤ 1 := by
          rw [Measure.real]; exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _)))
            (by rw [measure_univ, ENNReal.toReal_one])
        have h2 : capA d 2 ≤ 2 ^ d / (d : ℝ) := capA_le_div hd (by norm_num) le_rfl
        have h3 : (2 : ℝ) ^ d ≤ r ^ d := pow_le_pow_left₀ (by norm_num) hr2' d
        have h4 : (d : ℝ) * capA d 2 ≤ r ^ d := by
          have : (d : ℝ) * (2 ^ d / (d : ℝ)) = 2 ^ d := mul_div_cancel₀ _ (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ d by positivity)]
        exact le_trans h1 ((one_le_div (by positivity)).mpr h4)
    have hcnn : 0 ≤ C_fk * (4 : ℝ) ^ (d + 3) * B * ρ ^ (-(d : ℤ) - 1 - (j : ℤ)) :=
      mul_nonneg (by positivity) (zpow_nonneg hρ_pos.le _)
    calc (σ d).real capSet * (C_fk * (4 : ℝ) ^ (d + 3) * B * ρ ^ (-(d : ℤ) - 1 - (j : ℤ)))
        ≤ (r ^ d / ((d : ℝ) * capA d 2)) * (C_fk * (4 : ℝ) ^ (d + 3) * B * ρ ^ (-(d : ℤ) - 1 - (j : ℤ))) :=
          mul_le_mul_of_nonneg_right hcap_le hcnn
      _ = (C_fk * (4 : ℝ) ^ (d + 3) / ((d : ℝ) * capA d 2)) * B * r ^ d * ρ ^ (-(d : ℤ) - 1 - (j : ℤ)) := by ring
  have hF_aem : ∀ y ∈ s, ∀ j ≤ 2,
      AEStronglyMeasurable (fun ζ : Sphere d =>
        iteratedFDerivWithin ℝ j (fun z => φ ζ.1 * farKern d (z - ζ.1)) s y) (σ d) := by
    intro y hy j hj
    have hopen0 : IsOpen {v : E d | v ≠ 0} := isOpen_ne
    have hcont_fk : ContinuousOn (fun v : E d => iteratedFDeriv ℝ j (farKern d) v) {v : E d | v ≠ 0} :=
      ((contDiffOn_farKern d).continuousOn_iteratedFDerivWithin
        (by exact_mod_cast (le_top : (j : ℕ∞) ≤ (⊤ : ℕ∞))) hopen0.uniqueDiffOn).congr
        fun v hv => (iteratedFDerivWithin_of_isOpen j hopen0 hv).symm
    have hcont_cap : ContinuousOn (fun ζ' : Sphere d =>
        φ ζ'.1 • iteratedFDeriv ℝ j (farKern d) (y - ζ'.1)) capSet := by
      refine (hφ.comp continuous_subtype_val).continuousOn.smul ?_
      exact hcont_fk.comp (continuous_const.sub continuous_subtype_val).continuousOn fun ζ' hζ' =>
        norm_ne_zero_iff.mp (by linarith [hdist_far y hy ζ' hζ'])
    have haesm_ind : AEStronglyMeasurable (fun ζ : Sphere d =>
        capSet.indicator (fun ζ' : Sphere d => φ ζ'.1 • iteratedFDeriv ℝ j (farKern d) (y - ζ'.1)) ζ) (σ d) :=
      (aestronglyMeasurable_indicator_iff hcap_meas).mpr (hcont_cap.aestronglyMeasurable hcap_meas)
    refine haesm_ind.congr (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [iteratedFDerivWithin_of_isOpen j hs_open hy]
    by_cases hζ : ‖ζ.1 - z0.1‖ ≤ r
    · simp only [Set.indicator, capSet, mem_ofPred_eq, hζ, ↓reduceIte]
      have hfk2 : ContDiffOn ℝ 2 (farKern d) {x : E d | x ≠ 0} := (contDiffOn_farKern d).of_le (by simp)
      have hcd_sub : ContDiffAt ℝ 2 (fun z => farKern d (z - ζ.1)) y :=
        (hfk2.comp (contDiffOn_id.sub contDiffOn_const) fun z hz => by
          change z - ζ.1 ≠ 0; exact norm_ne_zero_iff.mp (by linarith [hdist_far z hz ζ hζ])).contDiffAt (hs_open.mem_nhds hy)
      rw [iteratedFDeriv_const_mul_apply_le hj _ hcd_sub, iteratedFDeriv_comp_sub j ζ.1]
    · have hgt : r < ‖ζ.1 - z0.1‖ := lt_of_not_ge hζ
      simp only [Set.indicator, capSet, mem_ofPred_eq, hζ, ↓reduceIte]
      have h0 : (fun z => φ ζ.1 * farKern d (z - ζ.1)) = (0 : E d → ℝ) := by
        funext z; simp [hsupp ζ hgt]
      rw [h0, iteratedFDeriv_zero, Pi.zero_apply]
  have hInt_ft : HasFTaylorSeriesUpToOn 2
      (fun y => ∫ ζ : Sphere d, φ ζ.1 * farKern d (y - ζ.1) ∂(σ d))
      (fun y j => ∫ ζ : Sphere d, iteratedFDerivWithin ℝ j (fun z => φ ζ.1 * farKern d (z - ζ.1)) s y ∂(σ d)) s := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound hs_open (bound := boundF)
      (fun y hy j hj => hF_aem y hy j (by exact_mod_cast hj))
      (Eventually.of_forall fun ζ y hy j hj => by
        rw [iteratedFDerivWithin_of_isOpen j hs_open hy]; exact hF_bd ζ y hy j (by exact_mod_cast hj))
      (fun j hj => (hboundF_int j (by exact_mod_cast hj)).1)
      (Eventually.of_forall fun ζ => (hF_cd ζ).ftaylorSeriesWithin hs_open.uniqueDiffOn)
  refine ⟨contDiffOn_const.mul hInt_ft.contDiffOn, hagree, fun y hy k hk => ?_⟩
  unfold G_far
  rw [iteratedFDeriv_const_mul_apply_le hk _ (hInt_ft.contDiffOn.contDiffAt (hs_open.mem_nhds hy)),
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (by norm_num) hd1_pos)]
  have heq := hInt_ft.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hs_open.uniqueDiffOn hy
  rw [← iteratedFDerivWithin_of_isOpen k hs_open hy, ← heq]
  have hnorm_int : ‖∫ ζ : Sphere d, iteratedFDerivWithin ℝ k (fun z => φ ζ.1 * farKern d (z - ζ.1)) s y ∂(σ d)‖ ≤
      (C_fk * (4 : ℝ) ^ (d + 3) / ((d : ℝ) * capA d 2)) * B * r ^ d * ρ ^ (-(d : ℤ) - 1 - (k : ℤ)) := by
    refine le_trans (norm_integral_le_integral_norm _) ?_
    have hint_n : Integrable (fun ζ : Sphere d =>
        ‖iteratedFDerivWithin ℝ k (fun z => φ ζ.1 * farKern d (z - ζ.1)) s y‖) (σ d) :=
      (hboundF_int k hk).1.mono' (hF_aem y hy k hk).norm (Eventually.of_forall fun ζ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), iteratedFDerivWithin_of_isOpen k hs_open hy]
        exact hF_bd ζ y hy k hk)
    refine le_trans (integral_mono hint_n (hboundF_int k hk).1 fun ζ => ?_) (hboundF_int k hk).2
    rw [iteratedFDerivWithin_of_isOpen k hs_open hy]; exact hF_bd ζ y hy k hk
  have hterm := mul_le_mul_of_nonneg_left hnorm_int (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd1_pos.le)
  have hnn : 0 ≤ B * r ^ d * ρ ^ (-(d : ℤ) - 1 - (k : ℤ)) :=
    mul_nonneg (mul_nonneg hB (pow_nonneg hr.le d)) (zpow_nonneg hρ_pos.le _)
  have hrew : C_far * B * r ^ d * ρ ^ (-(d : ℤ) - 1 - (k : ℤ)) =
      4 / ((d : ℝ) - 1) * (C_fk * (4 : ℝ) ^ (d + 3) / ((d : ℝ) * capA d 2) * B * r ^ d * ρ ^ (-(d : ℤ) - 1 - (k : ℤ))) +
      B * r ^ d * ρ ^ (-(d : ℤ) - 1 - (k : ℤ)) := by dsimp [C_far]; ring
  linarith

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint
