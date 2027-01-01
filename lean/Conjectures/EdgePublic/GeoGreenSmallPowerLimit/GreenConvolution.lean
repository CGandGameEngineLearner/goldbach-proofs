import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Green

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology Metric
open scoped Real

def conv (a : ℝ) (f : Y → ℝ) (w : Y) := ∫ y, f y * lap a (dot w y) ∂μ
def major (a : ℝ) (f : Y → ℝ) (w : Y) := ∫ y, f y * |lap a (dot w y)| ∂μ

variable {a : ℝ} {f : Y → ℝ}

lemma lap_prod (a : ℝ) (hf : Integrable f μ) :
    Integrable (fun p : Y × Y => f p.2 * lap a (dot p.1 p.2)) (μ.prod μ) := by
  have hc : Continuous (fun p : Y × Y => lap a (dot p.1 p.2)) :=
    (lap_cont a).comp (by unfold dot; fun_prop : Continuous (fun p : Y × Y => dot p.1 p.2))
  obtain ⟨C,hC⟩ := (isCompact_univ.image hc.norm).bddAbove
  exact (hf.comp_snd μ).mul_bdd hc.aestronglyMeasurable (.of_forall fun p => hC ⟨p,mem_univ _,rfl⟩)

lemma major_integrand (a : ℝ) (w : Y) (hf : Integrable f μ) :
    Integrable (fun y => f y * |lap a (dot w y)|) μ := by
  have h : Continuous (fun y => |lap a (dot w y)|) := ((lap_cont a).comp (dot_cont w)).abs
  obtain ⟨C,hC⟩ := (isCompact_univ.image h.norm).bddAbove
  exact hf.mul_bdd h.aestronglyMeasurable (.of_forall fun y => hC ⟨y,mem_univ _,rfl⟩)

lemma major_prod (a : ℝ) (hf : Integrable f μ) :
    Integrable (fun p : Y × Y => f p.2 * |lap a (dot p.1 p.2)|) (μ.prod μ) := by
  have hc : Continuous (fun p : Y × Y => |lap a (dot p.1 p.2)|) :=
    ((lap_cont a).comp (by unfold dot; fun_prop : Continuous (fun p : Y × Y => dot p.1 p.2))).abs
  obtain ⟨C,hC⟩ := (isCompact_univ.image hc.norm).bddAbove
  exact (hf.comp_snd μ).mul_bdd hc.aestronglyMeasurable (.of_forall fun p => hC ⟨p,mem_univ _,rfl⟩)

lemma conv_int (a : ℝ) (hf : Integrable f μ) : Integrable (conv a f) μ :=
  (lap_prod a hf).integral_prod_left

lemma major_int (a : ℝ) (hf : Integrable f μ) : Integrable (major a f) μ :=
  (major_prod a hf).integral_prod_left

lemma major_mass (ha : 0 < a) (hf : Integrable f μ) (hf0 : ∀ y, 0 ≤ f y) :
    (∫ w, major a f w ∂μ) ≤ 2 * (∫ y, f y ∂μ) := by
  unfold major
  rw [integral_integral_swap (f := fun w y => f y * |lap a (dot w y)|) (major_prod a hf), ← integral_const_mul]
  apply integral_mono (major_prod a hf).integral_prod_right (hf.const_mul 2)
  intro y
  simp only [integral_const_mul, dot_comm _ y]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (lap_mass ha y) (hf0 y)

lemma conv_major (a : ℝ) (f : Y → ℝ) (w : Y) : |conv a f w| ≤ major a (fun y => |f y|) w := by
  simpa only [conv,major,abs_mul] using
    abs_integral_le_integral_abs (μ := μ) (f := fun y => f y * lap a (dot w y))

lemma young_one (ha : 0 < a) (hf : Integrable f μ) :
    (∫ w, |conv a f w| ∂μ) ≤ 2 * (∫ y, |f y| ∂μ) :=
  (integral_mono (conv_int a hf).abs (major_int a hf.abs) (conv_major a f)).trans
    (major_mass ha hf.abs fun _ => abs_nonneg _)

lemma conv_sq (ha : 0 < a) (hf : Integrable f μ) (hf2 : Integrable (fun y => f y^2) μ)
    (w : Y) : conv a f w ^ 2 ≤ 2 * major a (fun y => f y^2) w := by
  let r := |conv a f w|
  have h0 : 0 ≤ r := abs_nonneg _
  have h1 : Integrable (fun y => |lap a (dot w y)|) μ :=
    ci ((lap_cont a).comp (dot_cont w)).abs
  have h : (∫ y, 4*r*(|f y| * |lap a (dot w y)|) ∂μ) ≤
      ∫ y, 4*(f y^2 * |lap a (dot w y)|) + r^2 * |lap a (dot w y)| ∂μ := by
    apply integral_mono ((major_integrand a w hf.abs).const_mul _)
      (((major_integrand a w hf2).const_mul _).add (h1.const_mul _))
    intro y
    have ht : 4*r * |f y| ≤ 4*f y^2 + r^2 := by
      nlinarith [sq_nonneg (2 * |f y|-r), sq_abs (f y)]
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_right ht (abs_nonneg (lap a (dot w y)))]
  rw [integral_add ((major_integrand a w hf2).const_mul _) (h1.const_mul _),
    integral_const_mul, integral_const_mul,integral_const_mul] at h
  have le : r ≤ major a (fun y => |f y|) w := conv_major a f w
  have hs : r^2 ≤ 2*major a (fun y => f y^2) w := by
    unfold major at le ⊢
    linarith only [h, mul_le_mul_of_nonneg_left le h0,
      mul_le_mul_of_nonneg_left (lap_mass ha w) (sq_nonneg r)]
  simpa only [r,sq_abs] using hs

lemma conv_sq_int (ha : 0 < a) (hf : Integrable f μ) (hf2 : Integrable (fun y => f y^2) μ) :
    Integrable (fun w => conv a f w ^ 2) μ := by
  have hm := (conv_int a hf).aestronglyMeasurable
  refine ((major_int a hf2).const_mul 2).mono' (by simp only [sq]; exact hm.mul hm) ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact conv_sq ha hf hf2 w

lemma young_two (ha : 0 < a) (hf : Integrable f μ) (hf2 : Integrable (fun y => f y^2) μ) :
    (∫ w, conv a f w ^ 2 ∂μ) ≤ 4 * (∫ y, f y^2 ∂μ) := by
  refine (integral_mono (conv_sq_int ha hf hf2) ((major_int a hf2).const_mul 2)
    (conv_sq ha hf hf2)).trans ?_
  rw [integral_const_mul]
  linarith [major_mass ha hf2 (fun _ => sq_nonneg _)]

end GLim.Heat
end
