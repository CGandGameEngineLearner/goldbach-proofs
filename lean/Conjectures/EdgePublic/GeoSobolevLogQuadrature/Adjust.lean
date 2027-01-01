import Conjectures.EdgePublic.GeoSobolevLogQuadrature.RadialBalance
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenSmooth
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenAffine

noncomputable section
namespace GSQ
open MeasureTheory Filter Metric Topology Set
open scoped ContDiff
variable {T R : ℝ}

def adjShape (a : ℝ) (u : ℂ) :=
  8*Real.pi*(1+a^2*‖u‖^2/4)^2 * (deriv bump (‖u‖^2) + ‖u‖^2 * deriv (deriv bump) (‖u‖^2))

lemma adj_smooth : ContDiff ℝ ∞ (Function.uncurry adjShape) := by
  have h := (contDiff_infty_iff_deriv.mp smooth_bump).2
  have hn : ContDiff ℝ ∞ (fun p : ℝ × ℂ => ‖p.2‖^2) := (contDiff_norm_sq ℝ).comp contDiff_snd
  exact (contDiff_const.mul ((contDiff_const.add
    (((contDiff_fst.pow 2).mul hn).div_const 4)).pow 2)).mul
    ((h.comp hn).add (hn.mul ((contDiff_infty_iff_deriv.mp h).2.comp hn)))

lemma adj_fixed (a : ℝ) : ContDiff ℝ 2 (adjShape a) :=
  (adj_smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)

theorem adj_scale (R : ℝ) (ht : 0 < T) :
    adjust R T = fun p : ℂ => (T^2)⁻¹ * adjShape (T/R) (0 + T⁻¹ • p) := by
  funext p
  have he : ‖T⁻¹ • p‖^2 = rad T p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),mul_pow,inv_pow,rad,div_eq_inv_mul]
  rw [adjust, lap_window, rho, adjShape, zero_add, he,
    show b R p^4 = (b R p^2)^2 by ring, b_sq,
    show (T/R)^2 * rad T p / 4 = ‖p‖^2 / (4*R^2) by
      rw [div_pow, div_mul_eq_mul_div, rad_norm ht]
      ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, one_mul]
  ring

theorem adj_diff (R : ℝ) (ht : 0 < T) : ContDiff ℝ 2 (adjust R T) := by
  rw [adj_scale R ht]
  exact contDiff_const.mul ((adj_fixed _).comp (contDiff_const.add
    ((contDiff_const (c := T⁻¹)).smul (contDiff_id (𝕜 := ℝ) (E := ℂ)))))

lemma adj_lap (R : ℝ) (ht : 0 < T) (p : ℂ) :
    lap (adjust R T) p = (T^4)⁻¹ * lap (adjShape (T/R)) (T⁻¹ • p) := by
  have hh : ContDiff ℝ 2 (fun p : ℂ => adjShape (T/R) (0 + T⁻¹ • p)) :=
    (adj_fixed _).comp (contDiff_const.add ((contDiff_const (c := T⁻¹)).smul (contDiff_id (𝕜 := ℝ) (E := ℂ))))
  rw [adj_scale R ht, Green.lap_mul _ _ hh.contDiffAt, Green.lap_shift _ _ _ (adj_fixed _),
    zero_add]
  ring

lemma adj_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ R T : ℝ, 0 < T → T ≤ R/8 →
    ∀ p ∈ ball (0:ℂ) (4*T), |lap (adjust R T) p| ≤ B/T^4 := by
  let F (z : ℝ × ℂ) := lap (adjShape z.1) z.2
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun _ =>
    (Green.param_lap (F := adjShape) (m := 0) (adj_smooth.contDiffAt.of_le (by simp))).continuousAt
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1) |>.prod
    (isCompact_closedBall (0:ℂ) 4)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1, by positivity, ?_⟩
  intro R T ht hr p hp
  have hR : 0 < R := by linarith
  have h0 : T/R ∈ Icc (0:ℝ) 1 := ⟨by positivity, (div_le_one hR).mpr (by linarith)⟩
  have hp' : T⁻¹ • p ∈ closedBall (0:ℂ) 4 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
      inv_mul_le_iff₀ ht]
    linarith [mem_ball_zero_iff.mp hp]
  rw [adj_lap R ht, abs_mul, abs_of_pos (by positivity : 0 < (T^4)⁻¹), div_eq_inv_mul (max B 1) (T^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.norm_eq_abs _).ge.trans
    ((hB (T/R,T⁻¹ • p) ⟨h0,hp'⟩).trans (le_max_left B 1))

end GSQ
