import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Basic

noncomputable section
namespace GSQ
open MeasureTheory
open scoped ComplexConjugate

def ellA (η : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := z + η * conj z
  map_add' z w := by simp only [map_add]; ring
  map_smul' c z := by
    simp only [RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring

def ellB (η : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := (z - η * conj z) / (1 - η * conj η)
  map_add' z w := by simp only [map_add]; ring
  map_smul' c z := by
    simp only [RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    ring

def ellU (η : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  (ellA η).comp (Complex.I • ellB η)

lemma ellA_apply (η z : ℂ) : ellA η z = z + η * conj z := rfl

lemma ellB_apply (η z : ℂ) : ellB η z = (z - η * conj z) / (1 - η * conj η) := rfl

lemma ellU_apply (η z : ℂ) : ellU η z = ellA η (Complex.I * ellB η z) := rfl

lemma ell_denom_ne {η : ℂ} (he : ‖η‖ < 1) : (1 - η * conj η) ≠ 0 := by
  intro h
  have h1 := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one, norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg η]

lemma ellBA {η : ℂ} (he : ‖η‖ < 1) (z : ℂ) : ellB η (ellA η z) = z := by
  rw [ellA_apply, ellB_apply, div_eq_iff (ell_denom_ne he)]
  simp only [map_add, map_mul, starRingEnd_self_apply]
  ring

lemma ellAB {η : ℂ} (he : ‖η‖ < 1) (z : ℂ) : ellA η (ellB η z) = z := by
  rw [ellA_apply, ellB_apply]
  simp only [map_div₀, map_sub, map_mul, map_one, starRingEnd_self_apply]
  rw [mul_comm (conj η) η, ← mul_div_assoc, ← add_div, div_eq_iff (ell_denom_ne he)]
  ring

lemma ellUA {η : ℂ} (he : ‖η‖ < 1) (z : ℂ) :
    ellU η (ellA η z) = ellA η (Complex.I * z) := by
  rw [ellU_apply, ellBA he]

lemma ellBU {η : ℂ} (he : ‖η‖ < 1) (z : ℂ) :
    ellB η (ellU η z) = Complex.I * ellB η z := by
  rw [ellU_apply, ellBA he]

lemma ellU_sq {η : ℂ} (he : ‖η‖ < 1) (z : ℂ) : ellU η (ellU η z) = -z := by
  rw [ellU_apply, ellBU he, ← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, ellAB he]

lemma ellU_formula {η : ℂ} (he : ‖η‖ < 1) (z : ℂ) :
    ellU η z = Complex.I * ((1 + η * conj η) * z - 2 * η * conj z) / (1 - η * conj η) := by
  rw [ellU_apply, ellA_apply, ellB_apply]
  simp only [map_div₀, map_sub, map_mul, map_one, starRingEnd_self_apply, Complex.conj_I]
  rw [mul_comm (conj η) η]
  field_simp [ell_denom_ne he]
  ring

lemma ellA_norm_le {η : ℂ} (he : ‖η‖ ≤ 1/4) (z : ℂ) :
    ‖ellA η z‖ ≤ 5/4 * ‖z‖ := by
  rw [ellA_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  nlinarith [norm_nonneg z]

lemma ellA_norm_ge {η : ℂ} (he : ‖η‖ ≤ 1/4) (z : ℂ) :
    3/4 * ‖z‖ ≤ ‖ellA η z‖ := by
  rw [ellA_apply]
  have h := norm_sub_norm_le z (-(η * conj z))
  rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_conj] at h
  nlinarith [norm_nonneg z]

lemma ellB_norm_le {η : ℂ} (he : ‖η‖ ≤ 1/4) (z : ℂ) :
    ‖ellB η z‖ ≤ 4/3 * ‖z‖ := by
  have h := ellA_norm_ge he (ellB η z)
  rw [ellAB (by linarith : ‖η‖ < 1)] at h
  linarith

lemma ellB_ne {η z : ℂ} (he : ‖η‖ < 1) (hz : z ≠ 0) : ellB η z ≠ 0 := by
  intro h
  apply hz
  rw [← ellAB he z, h, map_zero]

lemma ellA_ne {η z : ℂ} (he : ‖η‖ < 1) (hz : z ≠ 0) : ellA η z ≠ 0 := by
  intro h
  apply hz
  rw [← ellBA he z, h, map_zero]

lemma ellU_ne {η z : ℂ} (he : ‖η‖ < 1) (hz : z ≠ 0) : ellU η z ≠ 0 := by
  rw [ellU_apply]
  exact ellA_ne he (mul_ne_zero Complex.I_ne_zero (ellB_ne he hz))

lemma ellU_abs_det {η : ℂ} (he : ‖η‖ < 1) : |LinearMap.det (ellU η)| = 1 := by
  have h : (ellU η).comp (ellU η) = (-1 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ) := by
    apply LinearMap.ext
    intro z
    change ellU η (ellU η z) = (-1 : ℝ) • z
    rw [ellU_sq he, neg_one_smul]
  have hs := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex,
    mul_one] at hs
  nlinarith [sq_abs (LinearMap.det (ellU η)), abs_nonneg (LinearMap.det (ellU η))]

lemma ellU_preserving {η : ℂ} (he : ‖η‖ < 1) :
    MeasurePreserving (ellU η) volume volume := by
  have hd : LinearMap.det (ellU η) ≠ 0 := by
    exact abs_pos.mp (by rw [ellU_abs_det he]; exact zero_lt_one)
  refine ⟨(ellU η).continuous_of_finiteDimensional.measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd, abs_inv, ellU_abs_det he,
    inv_one, ENNReal.ofReal_one, one_smul]

end GSQ
