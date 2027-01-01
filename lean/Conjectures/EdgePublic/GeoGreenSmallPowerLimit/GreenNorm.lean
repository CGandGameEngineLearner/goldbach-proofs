import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenOperator
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenMixed

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology

def pairing (k l : ℝ → ℝ) (f : Y → ℝ) :=
  ∫ w, operator k f w * operator l f w ∂μ

lemma pairing_comm (k l : ℝ → ℝ) (f : Y → ℝ) :
    pairing k l f = pairing l k f := by
  unfold pairing
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

variable {k l m : ℝ → ℝ} {f : Y → ℝ} {A B a : ℝ}

lemma pairing_add (hk : Continuous k) (hl : Continuous l) (hm : Continuous m)
    (hf : Integrable f μ) :
    pairing (fun t => k t + l t) m f = pairing k m f + pairing l m f := by
  have he (w : Y) : operator (fun t => k t + l t) f w = operator k f w + operator l f w := by
    unfold operator
    simp_rw [mul_add]
    exact integral_add (operator_mul_int hk w hf) (operator_mul_int hl w hf)
  unfold pairing
  simp_rw [he,add_mul]
  exact integral_add (ci ((operator_cont hk hf).mul (operator_cont hm hf)))
    (ci ((operator_cont hl hf).mul (operator_cont hm hf)))

lemma pairing_bound (hk : Continuous k) (hl : Continuous l) (hA : 0 < A) (hB : 0 < B)
    (h₁ : ∀ w : Y, (∫ y, |k (dot w y)| ∂μ) ≤ A)
    (h₂ : ∀ w : Y, (∫ y, |l (dot w y)| ∂μ) ≤ B)
    (hf : Integrable f μ) (hf2 : Integrable (fun y => f y^2) μ) :
    |pairing k l f| ≤ A*B * (∫ y, f y^2 ∂μ) := by
  have hki := operator_sq_int hk hf
  have hli := operator_sq_int hl hf
  have hkl : Integrable (fun w => operator k f w * operator l f w) μ :=
    ci ((operator_cont hk hf).mul (operator_cont hl hf))
  have h : (∫ w, 2*A*B * |operator k f w * operator l f w| ∂μ) ≤
      ∫ w, B^2*operator k f w^2 + A^2*operator l f w^2 ∂μ := by
    apply integral_mono (hkl.abs.const_mul _) ((hki.const_mul _).add (hli.const_mul _))
    intro w
    have hs := sq_nonneg (B * |operator k f w| - A * |operator l f w|)
    rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at hs
    simp only [Pi.add_apply,abs_mul]
    linarith only [hs]
  rw [integral_const_mul,integral_add (hki.const_mul _) (hli.const_mul _),
    integral_const_mul,integral_const_mul] at h
  unfold pairing
  apply abs_integral_le_integral_abs.trans
  apply le_of_mul_le_mul_left _ (show 0 < 2*A*B by positivity)
  linarith only [h, mul_le_mul_of_nonneg_left (operator_bound hk hA h₁ hf hf2) (sq_nonneg B),
    mul_le_mul_of_nonneg_left (operator_bound hl hB h₂ hf hf2) (sq_nonneg A)]

lemma P_mass (ha : 0 < a) (w : Y) : (∫ y, |P a (dot w y)| ∂μ) ≤ 1 := by
  have h (y : Y) : 0 ≤ P a (dot w y) := by unfold P g; positivity
  simp_rw [abs_of_nonneg (h _), P]
  rw [integral_const_mul, g_mass ha, mul_div_cancel₀ _ (by positivity : 2*a ≠ 0)]
  exact sub_le_self _ (Real.exp_pos _).le

lemma pairing_P (ha : 0 < a) (hf : Integrable f μ) (hf2 : Integrable (fun y => f y^2) μ) :
    0 ≤ pairing (P a) (P a) f ∧ pairing (P a) (P a) f ≤ ∫ y, f y^2 ∂μ := by
  unfold pairing
  simp_rw [← sq]
  exact ⟨integral_nonneg fun _ => sq_nonneg _, by
    simpa only [one_pow,one_mul] using operator_bound (P_cont a) zero_lt_one (P_mass ha) hf hf2⟩

lemma pairing_res_P (ha : 0 < a) (hf : Integrable f μ)
    (hf2 : Integrable (fun y => f y^2) μ) :
    |pairing (dP a) (P a) f + pairing (lap a) (P a) f| ≤ 2/a * (∫ y, f y^2 ∂μ) := by
  rw [← pairing_add (dP_cont a) (lap_cont a) (P_cont a) hf]
  exact (pairing_bound ((dP_cont a).add (lap_cont a)) (P_cont a)
    (show 0 < 2/a by positivity) zero_lt_one (residual_mass ha) (P_mass ha) hf hf2).trans_eq (by rw [mul_one])

lemma pairing_res_lap (ha : 0 < a) (hf : Integrable f μ)
    (hf2 : Integrable (fun y => f y^2) μ) :
    |pairing (dP a) (lap a) f + pairing (lap a) (lap a) f| ≤ 4/a * (∫ y, f y^2 ∂μ) := by
  rw [← pairing_add (dP_cont a) (lap_cont a) (lap_cont a) hf]
  exact (pairing_bound ((dP_cont a).add (lap_cont a)) (lap_cont a)
    (show 0 < 2/a by positivity) (show (0:ℝ) < 2 by norm_num)
    (residual_mass ha) (lap_mass ha) hf hf2).trans_eq (by ring)

lemma pairing_dlap (ha : 0 < a) (hf : Integrable f μ)
    (hf2 : Integrable (fun y => f y^2) μ) :
    |pairing (dlap a) (lap a) f| ≤ 12 * (∫ y, f y^2 ∂μ) := by
  exact (pairing_bound (dlap_cont a) (lap_cont a) (by norm_num : (0:ℝ) < 6)
    (by norm_num : (0:ℝ) < 2) (dlap_mass ha) (lap_mass ha) hf hf2).trans_eq (by ring)

end GLim.Heat
end
