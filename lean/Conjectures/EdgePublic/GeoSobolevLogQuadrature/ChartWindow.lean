import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ChartMeasure
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecCap

noncomputable section
namespace GSQ
open GeoLogCrit MeasureTheory Filter Set

lemma chart_cap (a : S 2) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (ht' : t ≤ 1/8)
    (p : ℂ) : cap t (GCV.dot (chart a R p) a) = window (R*t) p := by
  let v := ‖p‖^2 / (4 * R^2)
  have h0 : 0 ≤ v := by unfold v; positivity
  have h1 : 0 < 1 + v := by linarith
  have h2 : 4*v/t^2 = ‖p‖^2/(R*t)^2 := by
    unfold v
    field_simp
  rw [chart_dot]
  change cap t ((1-v)/(1+v)) = bump (‖p‖^2/(R*t)^2)
  rw [← h2]
  by_cases hv : v ≤ 1
  · have h3 : 0 < 1 + (1-v)/(1+v) := by
      have hb : 0 ≤ (1-v)/(1+v) := div_nonneg (by linarith) h1.le
      linarith
    unfold cap
    rw [max_eq_right (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hv) h1.le))]
    congr 1
    field_simp
    ring
  · have hu : (1-v)/(1+v) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
    rw [spec_cap_zero ht (show (1-v)/(1+v) ≤ 1 - 2*t^2 by nlinarith)]
    symm
    exact bump_eq_zero ((le_div_iff₀ (by positivity : 0 < t^2)).mpr (by nlinarith))

lemma chart_mean (a : S 2) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (ht' : t ≤ 1/8) :
    (∫ p : ℂ, window (R*t) p * rho R p) = R ^ 2 * GCV.mean (cap t) := by
  have htst := spec_cap_test ht
  have hi := htst.atDot a
  have h := (chart_area a hR hi.meas hi.isph).2
  rw [GCV.dot_mean a _ htst.meas] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with p
  rw [GCV.dot_comm a, chart_cap a hR ht ht']

lemma chart_fluct {n : ℕ} (x : Fin n → S 2) {a : S 2} (ha : ∀ i, (x i).val ≠ -a.val)
    {R t : ℝ} (hR : 0 < R) (hn : (n:ℝ) = R^2) (ht : 0 < t) (ht' : t ≤ 1/8) :
    GCV.fluct x (cap t) a = nu (coord a R ∘ x) R (window (R*t)) := by
  unfold nu GCV.fluct
  rw [chart_mean a hR ht ht', hn]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply]
  rw [← chart_cap a hR ht ht', chart_coord a hR (ha i)]

end GSQ
