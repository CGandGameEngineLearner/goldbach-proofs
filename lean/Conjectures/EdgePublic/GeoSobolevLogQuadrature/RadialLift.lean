import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Radial

noncomputable section
namespace GSQ
open MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {n : ℕ} {R T : ℝ}

lemma rad_norm (ht : 0 < T) (p : ℂ) : T^2 * rad T p = ‖p‖^2 :=
  mul_div_cancel₀ _ (sq_pos_of_pos ht).ne'

lemma field_lift (R : ℝ) (ht : 0 < T) : Lifted R (window T) (fieldV R T) := by
  intro p u
  have hp := b_pos R p
  have hb : 1 + T^2 * rad T p / (4*R^2) = b R p ^ 2 := by rw [rad_norm ht, b_sq]
  change fderiv ℝ (fun z => bump (rad T z)) p u = _
  rw [radial_deriv (smooth_bump.differentiable (by simp)), fieldV, real_inner_smul_right,
    profile, rho, hb, real_inner_comm u p]
  have hi := Real.pi_pos
  field_simp
  ring

lemma window_balance (hR : 0 < R) (hn : (n:ℝ) = R^2) {x : Fin n → ℂ} (hx : maximal R x)
    (ht : 0 < T) :
    4*Real.pi*nu x R (window T) = pairVal x R (stress (fieldV R T)) +
      2 * ∑ i, drift R (fieldV R T) (x i) :=
  balance hR hn hx ((smooth_window T).of_le (by simp)) (window_support ht)
    (field_lift R ht) (smooth_field R T).continuous (field_support R ht)

lemma window_deriv (T : ℝ) (p u : ℂ) :
    fderiv ℝ (window T) p u = deriv bump (rad T p) * (2 * ⟪p,u⟫ / T^2) :=
  radial_deriv (smooth_bump.differentiable (by simp)) T p u

lemma window_second (T : ℝ) (p u : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ (window T) z u) p u =
      deriv (deriv bump) (rad T p) * (2 * ⟪p,u⟫ / T^2)^2 +
      deriv bump (rad T p) * (2 * ‖u‖^2 / T^2) := by
  let c (z : ℂ) := deriv bump (rad T z)
  let d (z : ℂ) := 2 * ⟪z,u⟫ / T^2
  have hd := (contDiff_infty_iff_deriv.mp smooth_bump).2.differentiable (by simp)
  have hc : DifferentiableAt ℝ c p :=
    (hd _).comp p ((smooth_rad T).differentiable (by simp) p)
  have heq : d = fun z => (2/T^2) * innerSL ℝ u z := by
    ext z
    unfold d
    change 2 * ⟪z,u⟫ / T^2 = (2/T^2)*⟪u,z⟫
    rw [real_inner_comm u z]
    ring
  have he : DifferentiableAt ℝ d p := by
    rw [heq]
    exact (innerSL ℝ u).differentiableAt.const_mul _
  have hd' : fderiv ℝ d p u = 2 * ‖u‖^2 / T^2 := by
    rw [heq]
    rw [fderiv_const_mul (innerSL ℝ u).differentiableAt,
      ContinuousLinearMap.fderiv,smul_apply,smul_eq_mul]
    change 2 / T^2 * ⟪u,u⟫ = _
    rw [real_inner_self_eq_norm_sq]
    ring
  simp only [window_deriv]
  change fderiv ℝ (fun z => c z * d z) p u = _
  rw [fderiv_fun_mul hc he, add_apply, smul_apply, smul_apply, hd']
  unfold c
  rw [radial_deriv hd]
  simp only [smul_eq_mul, d]
  ring

end GSQ
