import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenConvolution

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology Metric

def operator (k : ℝ → ℝ) (f : Y → ℝ) (w : Y) := ∫ y, f y * k (dot w y) ∂μ

variable {k : ℝ → ℝ} {f : Y → ℝ} {A : ℝ}

lemma operator_mul_int (hk : Continuous k) (w : Y) (hf : Integrable f μ) :
    Integrable (fun y => f y * k (dot w y)) μ := by
  have hc : Continuous (fun y => k (dot w y)) := hk.comp (dot_cont w)
  obtain ⟨C,hC⟩ := (isCompact_univ.image hc.norm).bddAbove
  exact hf.mul_bdd hc.aestronglyMeasurable (.of_forall fun y => hC ⟨y,mem_univ _,rfl⟩)

lemma operator_cont (hk : Continuous k) (hf : Integrable f μ) :
    Continuous (operator k f) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hk.continuousOn
  refine continuous_of_dominated (F := fun w y => f y * k (dot w y))
    (fun w => (operator_mul_int hk w hf).aestronglyMeasurable)
    (fun w => .of_forall fun y => ?_) (hf.norm.mul_const M) (.of_forall fun y => ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ (dot_range w y)) (norm_nonneg _)
  simp_rw [dot_comm _ y]
  exact continuous_const.mul (hk.comp (dot_cont y))

lemma operator_int (hk : Continuous k) (hf : Integrable f μ) :
    Integrable (operator k f) μ := ci (operator_cont hk hf)

lemma operator_sq_int (hk : Continuous k) (hf : Integrable f μ) :
    Integrable (fun w => operator k f w ^ 2) μ := ci ((operator_cont hk hf).pow 2)

lemma operator_prod (hk : Continuous k) (hf : Integrable f μ) :
    Integrable (fun p : Y × Y => f p.2 * k (dot p.1 p.2)) (μ.prod μ) := by
  have hc : Continuous (fun p : Y × Y => k (dot p.1 p.2)) :=
    hk.comp (by unfold dot; fun_prop : Continuous (fun p : Y × Y => dot p.1 p.2))
  obtain ⟨C,hC⟩ := (isCompact_univ.image hc.norm).bddAbove
  exact (hf.comp_snd μ).mul_bdd hc.aestronglyMeasurable (.of_forall fun p => hC ⟨p,mem_univ _,rfl⟩)

lemma operator_mass (hk : Continuous k) (hm : ∀ w : Y, (∫ y, k (dot w y) ∂μ) ≤ A)
    (hf : Integrable f μ) (hf0 : ∀ y, 0 ≤ f y) :
    (∫ w, operator k f w ∂μ) ≤ A * (∫ y, f y ∂μ) := by
  unfold operator
  rw [integral_integral_swap (f := fun w y => f y * k (dot w y)) (operator_prod hk hf),
    ← integral_const_mul]
  apply integral_mono (operator_prod hk hf).integral_prod_right (hf.const_mul _)
  intro y
  simp only [integral_const_mul, dot_comm _ y]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hm y) (hf0 y)

lemma operator_point (hk : Continuous k) (hA : 0 < A)
    (hm : ∀ w : Y, (∫ y, |k (dot w y)| ∂μ) ≤ A) (hf : Integrable f μ)
    (hf2 : Integrable (fun y => f y^2) μ) (w : Y) :
    operator k f w ^ 2 ≤ A * operator (fun t => |k t|) (fun y => f y^2) w := by
  let r := |operator k f w|
  have h0 : 0 ≤ r := abs_nonneg _
  have h1 : Integrable (fun y => |k (dot w y)|) μ := ci (hk.comp (dot_cont w)).abs
  have h : (∫ y, 2*A*r*(|f y| * |k (dot w y)|) ∂μ) ≤
      ∫ y, A^2*(f y^2 * |k (dot w y)|) + r^2 * |k (dot w y)| ∂μ := by
    apply integral_mono ((operator_mul_int hk.abs w hf.abs).const_mul _)
      (((operator_mul_int hk.abs w hf2).const_mul _).add (h1.const_mul _))
    intro y
    have ht : 2*A*r * |f y| ≤ A^2*f y^2 + r^2 := by
      have hz := sq_nonneg (A * |f y| - r)
      rw [sub_sq,mul_pow,sq_abs] at hz
      linarith
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg (k (dot w y)))]
  rw [integral_add ((operator_mul_int hk.abs w hf2).const_mul _) (h1.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at h
  have le : r ≤ ∫ y, |f y| * |k (dot w y)| ∂μ := by
    simpa only [r,operator,abs_mul] using
      abs_integral_le_integral_abs (μ := μ) (f := fun y => f y * k (dot w y))
  have hs : r^2 ≤ A * operator (fun t => |k t|) (fun y => f y^2) w := by
    unfold operator
    apply le_of_mul_le_mul_left _ hA
    linarith only [h,mul_le_mul_of_nonneg_left le (mul_nonneg hA.le h0),
      mul_le_mul_of_nonneg_left (hm w) (sq_nonneg r)]
  simpa only [r,sq_abs] using hs

lemma operator_bound (hk : Continuous k) (hA : 0 < A)
    (hm : ∀ w : Y, (∫ y, |k (dot w y)| ∂μ) ≤ A) (hf : Integrable f μ)
    (hf2 : Integrable (fun y => f y^2) μ) :
    (∫ w, operator k f w ^ 2 ∂μ) ≤ A^2 * (∫ y, f y^2 ∂μ) := by
  refine (integral_mono (operator_sq_int hk hf) ((operator_int hk.abs hf2).const_mul A)
    (operator_point hk hA hm hf hf2)).trans ?_
  rw [integral_const_mul,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (operator_mass hk.abs hm hf2 (fun _ => sq_nonneg _)) hA.le

end GLim.Heat
end
