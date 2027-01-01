import Conjectures.EdgePublic.GeoCapCountVariance
import Conjectures.EdgePublic.GeoCriticalQuadratureConstant

noncomputable section
namespace GSQ
open MeasureTheory Polynomial

variable {P : ℕ → ℝ → ℝ} {n : ℕ}

lemma spec_leg (h : CQ.Leg P) (k : ℕ) : P k = GCV.φ k := by
  obtain ⟨_,_,hu,hv⟩ := CQ.leg_deriv_props h.zero h.one h.recu
  induction k with
  | zero =>
    funext t
    simp [h.zero,GCV.φ,GCV.P]
  | succ k ih =>
    funext t
    have ed : deriv (P k) t = (derivative (GCV.P k)).eval t := by
      rw [ih]
      exact ((GCV.P k).hasDerivAt t).deriv
    have ee : ((k:ℝ)+1) * P (k+1) t =
        ((k:ℝ)+1) * (t * P k t) + (t^2-1) * deriv (P k) t := by
      linear_combination t * hu k t - hv k t
    rw [ed,ih] at ee
    apply mul_left_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity)
    rw [ee]
    unfold GCV.φ
    rw [GCV.P]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_sub, eval_pow, eval_one]
    field_simp

lemma spec_len (h : CQ.Leg P) (k : ℕ) : GCV.len k = 1 / (2*(k:ℝ)+1) := by
  rw [GCV.len,GCV.cf,← spec_leg h k,GCV.mean_integral,
    CQ.leg_orthog h.zero h.one h.recu k k,ite_eq_left rfl]
  ring

lemma spec_project (h : CQ.Leg P) (k : ℕ) (x y : CQ.Y) :
    (∫ p, GCV.φ k (GCV.dot x p) * GCV.φ k (GCV.dot y p) ∂GeoLogCrit.sigma 2) =
    CQ.Z P k x y * GCV.len k := by
  have hh : GCV.len k =
      ∫ p, GCV.φ k (GCV.dot CQ.north p) * GCV.φ k (GCV.dot CQ.north p)
        ∂GeoLogCrit.sigma 2 :=
    (GCV.dot_mean CQ.north _ ((GCV.test_φ k).mul (GCV.test_φ k)).meas).symm
  rw [hh,← spec_leg h k]
  change (∫ p, CQ.Z P k x p * CQ.Z P k y p ∂GeoLogCrit.sigma 2) =
    CQ.Z P k x y * (∫ p, CQ.Z P k CQ.north p * CQ.Z P k CQ.north p ∂GeoLogCrit.sigma 2)
  rw [GeoLogCrit.sigma, integral_smul_measure, integral_smul_measure]
  change ((CQ.sigma 2 Set.univ)⁻¹).toReal *
      (∫ p, CQ.Z P k x p * CQ.Z P k y p ∂CQ.sigma 2) =
    CQ.Z P k x y * (((CQ.sigma 2 Set.univ)⁻¹).toReal *
      (∫ p, CQ.Z P k CQ.north p * CQ.Z P k CQ.north p ∂CQ.sigma 2))
  rw [h.project]
  ring

lemma spec_weight (h : CQ.Leg P) (x : Fin n → CQ.Y) {k : ℕ} (hk : 1 ≤ k) :
    GCV.weight x k = (2*(k:ℝ)+1) * ∑ i, ∑ j, CQ.Z P k (x i) (x j) := by
  have hh := GCV.cov_sum x hk (GCV.test_φ k)
  simp_rw [spec_project h k,← Finset.sum_mul] at hh
  rw [GCV.weight,GCV.energy]
  simp_rw [pow_two]
  rw [hh,spec_len h k]
  field_simp

end GSQ
