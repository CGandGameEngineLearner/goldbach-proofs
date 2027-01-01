import Conjectures.EdgePublic.GeoSobolevLogQuadrature.RadialLift
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSpin

noncomputable section
namespace GSQ
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {T R : ℝ}

def traceV (R T : ℝ) (p : ℂ) : ℝ :=
  profile R T (rad T p) + rad T p * deriv (profile R T) (rad T p)

def spinV (R T : ℝ) (p q : ℂ) : ℝ :=
  deriv (profile R T) (rad T p) / T^2 * spin (p^2) (p-q)

def linearV (R T : ℝ) (p q : ℂ) : ℝ :=
  profile R T (rad T p) + deriv (profile R T) (rad T p) / T^2 *
    (2 * ⟪p,p-q⟫^2 / ‖p-q‖^2)

lemma linear_split (R T : ℝ) {p q : ℂ} (h : p ≠ q) :
    linearV R T p q = traceV R T p + spinV R T p q := by
  rw [linearV, traceV, spinV, spin_trace p (sub_ne_zero.mpr h)]
  unfold rad
  ring

lemma lap_window (T : ℝ) (p : ℂ) :
    lap (window T) p = (4/T^2) *
      (deriv bump (rad T p) + rad T p * deriv (deriv bump) (rad T p)) := by
  have hid : ⟪p,(1:ℂ)⟫^2 + ⟪p,Complex.I⟫^2 = ‖p‖^2 := by
    rw [Complex.sq_norm]
    simp [Complex.inner, Complex.normSq_apply, sq]
  rw [lap,window_second,window_second,Complex.norm_I,norm_one]
  unfold rad
  conv_rhs =>
    arg 2
    arg 2
    arg 1
    rw [← hid]
  ring

lemma profile_deriv (R T s : ℝ) :
    deriv (profile R T) s =
      (8 * Real.pi / T^2) * (2 * (1 + T^2*s/(4*R^2)) * (T^2 / (4*R^2))) * deriv bump s +
      (8 * Real.pi / T^2) * (1 + T^2*s/(4*R^2))^2 * deriv (deriv bump) s := by
  have h := ((((((hasDerivAt_id' s).const_mul (T^2)).div_const (4*R^2)).const_add 1).pow 2).const_mul
    (8*Real.pi/T^2)).mul (((contDiff_infty_iff_deriv.mp smooth_bump).2.differentiable
      (by simp) s).hasDerivAt)
  change deriv (profile R T) s = _
  exact h.deriv.trans (by simp only [Pi.pow_apply]; ring)

lemma curvature (hr : 0 < R) (ht : 0 < T) (p : ℂ) :
    traceV R T p - 2 * drift R (fieldV R T) p = lap (window T) p / (2 * rho R p) := by
  have hb := b_pos R p
  have hpi := Real.pi_pos
  have hd : 0 < 4*R^2 + ‖p‖^2 := by positivity
  rw [traceV,profile_deriv,drift,fieldV,real_inner_smul_right,real_inner_self_eq_norm_sq,
    profile, lap_window, rho, show b R p ^ 4 = (b R p^2)^2 by ring, b_sq, rad_norm ht]
  unfold rad
  field_simp
  ring

end GSQ
