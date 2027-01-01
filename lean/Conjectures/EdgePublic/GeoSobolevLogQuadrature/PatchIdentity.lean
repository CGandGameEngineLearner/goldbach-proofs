import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PatchTaylor

noncomputable section
namespace GSQ.Patch
open Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {T r : ℝ} {z d p q : ℂ}

lemma radial_scale (ht : 0 < T) (z : ℂ) : rad T (T • z) = ‖z‖^2 := by
  rw [rad,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp

lemma factor (R : ℝ) (ht : 0 < T) (hp : p = T • z)
    (he : p-q = r • d) :
    profile R T (rad T q) = coeff (kappa R T) (‖z-(r/T) • d‖^2) / T^2 := by
  have hq : q = T • (z-(r/T) • d) := by
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ ht.ne',← he,← hp,sub_sub_cancel]
  rw [hq,radial_scale ht,profile_eq]

lemma stress_field (R T : ℝ) (hne : p ≠ q) :
    stress (fieldV R T) p q = profile R T (rad T q) +
      (profile R T (rad T p)-profile R T (rad T q)) * ⟪p,p-q⟫ / ‖p-q‖^2 := by
  have he : fieldV R T p - fieldV R T q =
      (profile R T (rad T p)-profile R T (rad T q)) • p + profile R T (rad T q) • (p-q) := by
    rw [fieldV,fieldV,sub_smul,smul_sub]
    abel
  have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [stress, he, inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm (p-q) p]
  field_simp
  ring

lemma spin_scale_eq (R : ℝ) (ht : 0 < T) (hr : 0 < r)
    (hp : p = T • z) (he : p-q = r • d) :
    spinV R T p q = angle (kappa R T) z d / T^2 := by
  rw [spinV,he,hp,radial_scale ht,profile_d_eq, Complex.real_smul,
    Complex.real_smul,mul_pow,← Complex.ofReal_pow, spin_scale hr.ne',spin_left_scale]
  unfold angle
  field_simp

lemma linear_scale_eq (R : ℝ) (ht : 0 < T) (hr : 0 < r)
    (hp : p = T • z) (he : p-q = r • d) :
    linearV R T p q =
    (coeff (kappa R T) (‖z‖^2) +
      slope (kappa R T) (‖z‖^2) * (2 * ⟪z,d⟫^2 / ‖d‖^2)) / T^2 := by
  rw [linearV, he,hp,radial_scale ht,profile_d_eq,profile_eq,
    real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  by_cases hd : d = 0
  · simp [hd]
  field_simp

lemma stress_scale_eq (R : ℝ) (ht : 0 < T) (hr : 0 < r) (hd : d ≠ 0)
    (hp : p = T • z) (he : p-q = r • d) :
    stress (fieldV R T) p q =
      (coeff (kappa R T) (‖z-(r/T) • d‖^2) -
        q1 (r/T,kappa R T,z,d) * ⟪z,d⟫ / ‖d‖^2) / T^2 := by
  have hn : p ≠ q := sub_ne_zero.mp (he.symm ▸ smul_ne_zero hr.ne' hd)
  have hf := quot1_eq (r/T) (kappa R T) z d
  have hs : coeff (kappa R T) (‖z‖^2) - coeff (kappa R T) (‖z-(r/T) • d‖^2) =
      -(r/T * q1 (r/T,kappa R T,z,d)) := by rw [← hf,neg_sub]
  rw [stress_field R T hn,factor R ht hp he,he,hp,radial_scale ht,profile_eq,
    ← sub_div,hs,real_inner_smul_left,real_inner_smul_right,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs]
  field_simp
  ring

lemma rest_eq (a b : ℝ) (z d : ℂ) :
    (coeff b (‖z-a • d‖^2) - q1 (a,b,z,d) * ⟪z,d⟫ / ‖d‖^2) -
    (coeff b (‖z‖^2) + slope b (‖z‖^2) * (2 * ⟪z,d⟫^2 / ‖d‖^2)) =
      a * rest a b z d := by
  have h := sub_eq_iff_eq_add.mp (quot1_eq a b z d)
  rw [h,rest,quot2_eq]
  ring

lemma radial_split (R : ℝ) (ht : 0 < T) (hr : 0 < r) (hd : d ≠ 0)
    (hp : p = T • z) (he : p-q = r • d) :
    stress (fieldV R T) p q = linearV R T p q + (r/T) * rest (r/T) (kappa R T) z d / T^2 := by
  rw [← sub_eq_iff_eq_add',stress_scale_eq R ht hr hd hp he,
    linear_scale_eq R ht hr hp he,← sub_div,rest_eq]

lemma res_split (R W : ℝ) (ht : 0 < T) (hr : 0 < r) (hd : d ≠ 0)
    (hp : p = T • z) (he : p-q = r • d) :
    residual R T W p q - traceV R T p =
      ((r/T) * rest (r/T) (kappa R T) z d +
        (1-window W (p-q)) * angle (kappa R T) z d) / T^2 := by
  have hn : p ≠ q := sub_ne_zero.mp (he.symm ▸ smul_ne_zero hr.ne' hd)
  rw [residual,twist,radial_split R ht hr hd hp he,linear_split R T hn,spin_scale_eq R ht hr hp he]
  ring

end GSQ.Patch
