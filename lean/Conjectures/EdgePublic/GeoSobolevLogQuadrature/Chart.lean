import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Basic
import Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv
import Conjectures.EdgePublic.GeoCapCountVariance

noncomputable section
namespace GSQ

open GeoLogCrit MeasureTheory Set Filter Metric
open Conjectures.EdgePublic.GeoCapHalfPowerTransition.Part1bStereoAndDiv

abbrev plane : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

def chart (a : S 2) (R : ℝ) (p : ℂ) : S 2 :=
  stereoS a (tangentFrame a) (tangentFrame_ortho a) R⁻¹ (plane p)

def coord (a : S 2) (R : ℝ) (y : S 2) : ℂ :=
  plane.symm (stereoInv a (tangentFrame a) R⁻¹ y.val)

lemma coord_chart (a : S 2) {R : ℝ} (hR : 0 < R) (p : ℂ) :
    coord a R (chart a R p) = p := by
  unfold coord chart stereoS
  rw [stereoInv_stereo a (tangentFrame a) (tangentFrame_ortho a) (inv_pos.mpr hR)]
  exact plane.symm_apply_apply p

lemma chart_coord (a : S 2) {R : ℝ} (hR : 0 < R) {x : S 2} (hx : x.val ≠ -a.val) :
    chart a R (coord a R x) = x := by
  apply Subtype.ext
  unfold coord chart stereoS
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact stereo_stereoInv a (tangentFrame a) (tangentFrame_ortho a) (inv_pos.mpr hR) hx

lemma chart_injective (a : S 2) {R : ℝ} (hR : 0 < R) :
    Function.Injective (chart a R) :=
  Function.LeftInverse.injective (coord_chart a hR)

lemma chart_weight (R : ℝ) (p : ℂ) :
    stereoWeight R⁻¹ (plane p) = b R p := by
  unfold stereoWeight b
  rw [LinearIsometryEquiv.norm_map, inv_pow]
  congr 1
  ring

lemma chart_dist (a : S 2) {R : ℝ} (hR : 0 < R) (p q : ℂ) :
    dist (chart a R p) (chart a R q) * R = ‖p - q‖ / (b R p * b R q) := by
  have h := stereo_chord_dist a (tangentFrame a) (tangentFrame_ortho a) (inv_pos.mpr hR)
    (plane p) (plane q)
  rw [div_inv_eq_mul, ← map_sub, LinearIsometryEquiv.norm_map, chart_weight, chart_weight] at h
  rw [Subtype.dist_eq, dist_eq_norm]
  exact h

lemma chart_center (a : S 2) {R : ℝ} (hR : 0 < R) (p : ℂ) :
    dist (chart a R p) a * R = ‖p‖ / b R p := by
  have h := stereo_dist_center a (tangentFrame a) (tangentFrame_ortho a) (inv_pos.mpr hR)
    (plane p)
  rw [div_inv_eq_mul, LinearIsometryEquiv.norm_map, chart_weight] at h
  rw [Subtype.dist_eq, dist_eq_norm]
  exact h

lemma chart_dot (a : S 2) (R : ℝ) (p : ℂ) :
    GCV.dot (chart a R p) a =
      (1 - ‖p‖^2 / (4 * R^2)) / (1 + ‖p‖^2 / (4 * R^2)) := by
  have ha : ‖a.val‖ = 1 := mem_sphere_zero_iff_norm.mp a.property
  unfold GCV.dot chart stereoS stereo
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    tangentFrame_ortho, real_inner_self_eq_norm_sq, ha, LinearIsometryEquiv.norm_map]
  ring

lemma avoids_poles {n : ℕ} (x : Fin n → S 2) :
    ∀ᵐ a ∂sigma 2, ∀ i, (x i).val ≠ -a.val := by
  rw [ae_all_iff]
  intro i
  have hm : ∀ᵐ u ∂GCV.seg, u ≠ -1 := by
    rw [ae_iff]
    simp [GCV.seg]
  have ha := (ae_map_iff (GCV.dot_cont (x i)).measurable.aemeasurable
    (p := fun t => t ≠ -1) (measurableSet_singleton _).compl).mp (by rw [GCV.map_dot]; exact hm)
  filter_upwards [ha] with a ha
  intro h
  apply ha
  change inner ℝ (x i).val a.val = -1
  rw [h, inner_neg_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp a.property]
  norm_num

end GSQ
