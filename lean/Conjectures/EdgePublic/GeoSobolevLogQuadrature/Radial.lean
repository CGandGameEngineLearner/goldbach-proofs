import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Balance
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecBump
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenPair

noncomputable section
namespace GSQ
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

def rad (T : ℝ) (p : ℂ) : ℝ := ‖p‖ ^ 2 / T ^ 2

def profile (R T s : ℝ) : ℝ :=
  (8 * Real.pi / T^2) * (1 + T^2*s/(4*R^2))^2 * deriv bump s

def fieldV (R T : ℝ) (p : ℂ) : ℂ := profile R T (rad T p) • p

lemma smooth_rad (T : ℝ) : ContDiff ℝ ∞ (rad T) :=
  (contDiff_norm_sq ℝ).div_const _

lemma smooth_bump : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 3)

lemma smooth_window (T : ℝ) : ContDiff ℝ ∞ (window T) :=
  smooth_bump.comp (smooth_rad T)

lemma smooth_profile (R T : ℝ) : ContDiff ℝ ∞ (profile R T) := by
  have hd : ContDiff ℝ ∞ (deriv bump) := (contDiff_infty_iff_deriv.mp smooth_bump).2
  exact (contDiff_const.mul ((contDiff_const.add
    ((contDiff_const.mul contDiff_id).div_const _)).pow 2)).mul hd

lemma smooth_field (R T : ℝ) : ContDiff ℝ ∞ (fieldV R T) :=
  ((smooth_profile R T).comp (smooth_rad T)).smul contDiff_id

lemma rad_large {T : ℝ} (ht : 0 < T) {p : ℂ} (hp : p ∉ ball (0:ℂ) (3*T)) :
    4 < rad T p := by
  rw [mem_ball_zero_iff, not_lt] at hp
  apply (lt_div_iff₀ (sq_pos_of_pos ht)).mpr
  nlinarith

lemma window_support {T : ℝ} (ht : 0 < T) : HasCompactSupport (window T) :=
  Green.support_of_ball (c := 0) (D := 3*T) fun _ hp => bump_eq_zero (rad_large ht hp).le

lemma bump_deriv_zero {s : ℝ} (hs : 4 < s) : deriv bump s = 0 := by
  have he : bump =ᶠ[𝓝 s] fun _ => (0:ℝ) :=
    (lt_mem_nhds hs).mono fun _ h => bump_eq_zero (le_of_lt h)
  rw [he.deriv_eq, deriv_const]

lemma field_support (R : ℝ) {T : ℝ} (ht : 0 < T) : HasCompactSupport (fieldV R T) := by
  refine (isCompact_closedBall (0:ℂ) (3*T)).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ isClosed_closedBall
  intro p hz
  refine ball_subset_closedBall ?_
  by_contra hp
  apply hz
  simp only [fieldV,profile,bump_deriv_zero (rad_large ht hp),mul_zero,zero_smul]

lemma radial_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f) (T : ℝ) (p u : ℂ) :
    fderiv ℝ (fun z => f (rad T z)) p u = deriv f (rad T p) * (2 * ⟪p,u⟫ / T^2) := by
  have hh := ((hf (rad T p)).hasDerivAt.comp_hasFDerivAt p
    ((smooth_rad T).differentiable (by simp) p).hasFDerivAt).fderiv
  have ha : fderiv ℝ (rad T) p u = 2 * ⟪p,u⟫ / T^2 := by
    have hd := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul (T^2)⁻¹).fderiv
    rw [show rad T = fun z : ℂ => (T^2)⁻¹ * ‖z‖^2 by ext; rw [rad, div_eq_inv_mul], hd]
    simp [two_smul, two_mul, div_eq_inv_mul]
    ring
  change fderiv ℝ (f ∘ rad T) p u = _
  rw [hh, smul_apply, ha, smul_eq_mul]

end GSQ
