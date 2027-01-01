import Conjectures.EdgePublic.GeoSobolevLogQuadrature.BackgroundLog
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Stationary

noncomputable section
namespace GSQ
open MeasureTheory Topology Filter
open scoped RealInnerProductSpace

variable {R : ℝ}

def ray (p u q : ℂ) : ℝ := ⟪p-q, u⟫ / ‖p-q‖^2

lemma ray_abs (p u q : ℂ) : |ray p u q| ≤ ‖u‖ / ‖p-q‖ := by
  by_cases hp : p = q
  · simp [ray, hp]
  have hd : 0 < ‖p-q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
  rw [ray, abs_div, abs_of_pos (sq_pos_of_pos hd)]
  exact (div_le_div_of_nonneg_right (abs_real_inner_le_norm (p-q) u) (sq_nonneg _)).trans_eq
    (by field_simp)

lemma ray_major (R : ℝ) (p u q : ℂ) :
    ‖ray p u q * rho R q‖ ≤ major R p u q := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rho_pos R q)]
  exact mul_le_mul_of_nonneg_right (ray_abs p u q) (rho_pos _ _).le

lemma ray_int (hR : 0 < R) (p u : ℂ) :
    Integrable (fun q => ray p u q * rho R q) := by
  apply (major_int hR p u).mono' _ (Eventually.of_forall (ray_major R p u))
  have hc := Green.contRho R
  unfold ray
  exact ((Continuous.measurable (by fun_prop : Continuous (fun q => ⟪p-q,u⟫))).div
    (by fun_prop : Measurable (fun q => ‖p-q‖^2)) |>.mul hc.measurable).aestronglyMeasurable

def lineLog (R : ℝ) (p u q : ℂ) (t : ℝ) : ℝ :=
  Real.log ‖p + t • u - q‖ * rho R q

lemma lineLog_deriv (R : ℝ) {p q : ℂ} (u : ℂ) (hq : p ≠ q) :
    HasDerivAt (lineLog R p u q) (ray p u q * rho R q) 0 := by
  have hv : HasDerivAt (fun t : ℝ => p + t • u - q) u 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add p).sub_const q
  have he : ‖p + (0:ℝ) • u - q‖ ^ 2 ≠ 0 := by
    simp only [zero_smul, add_zero]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq))
  have h := ((hv.norm_sq.log he).div_const 2).mul_const (rho R q)
  simp only [zero_smul, add_zero, Real.log_pow, Nat.cast_ofNat] at h
  convert h using 1
  · ext t
    unfold lineLog
    ring
  · unfold ray
    ring

lemma lineLog_integrable (hR : 0 < R) (p u : ℂ) (t : ℝ) :
    Integrable (fun q => slope (lineLog R p u q) 0 t) := by
  simp only [slope_def_field, lineLog, zero_smul, add_zero, sub_zero]
  exact ((background_log hR (p+t • u)).1.sub (background_log hR p).1).div_const t

lemma slope_major (R : ℝ) (p u : ℂ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ q : ℂ, slope (lineLog R p u q) 0 t ≤ major R p u q := by
  have hne (x : ℂ) : ∀ᵐ q : ℂ, q ≠ x := by simp [ae_iff]
  filter_upwards [hne p, hne (p + t • u)] with q h0 h1
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h0))
  have hd' := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h1))
  have hu : ‖p + t • u - q‖ ≤ ‖p-q‖ + t * ‖u‖ := by
    rw [show p + t • u - q = p - q + t • u by abel]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using norm_add_le (p-q) (t • u)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hd' hd)
  rw [Real.log_div hd'.ne' hd.ne'] at hlog
  simp only [slope_def_field, lineLog, zero_smul, add_zero, sub_zero, major]
  rw [← sub_mul, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (rho_pos R q).le
  apply (div_le_iff₀ ht).mpr
  apply hlog.trans
  field_simp
  linarith

end GSQ
