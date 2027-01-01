import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenOperator
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenMixed

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

variable {k l : ℝ → ℝ} {f : Y → ℝ}

private lemma swap_points (x y : Y) :
    ∃ T : E 2 ≃ₗᵢ[ℝ] E 2, sphereIsoEquiv T x = y ∧ sphereIsoEquiv T y = x := by
  have h : ‖x.val‖ = ‖y.val‖ := by
    rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property]
  let T := (ℝ ∙ (x.val - y.val))ᗮ.reflection
  have h₁ : T x.val = y.val := Submodule.reflection_sub h
  have h₂ : T (T x.val) = x.val := Submodule.reflection_reflection _ _
  rw [h₁] at h₂
  exact ⟨T, Subtype.ext h₁, Subtype.ext h₂⟩

lemma mixed_zero_single (a : ℝ) (x y : Y) :
    (∫ w, mixed a (dot w x) (dot w y) ∂μ) = 0 := by
  obtain ⟨T,hx,hy⟩ := swap_points x y
  have he : (∫ w, mixed a (dot w y) (dot w x) ∂μ) =
      ∫ w, mixed a (dot w x) (dot w y) ∂μ := by
    rw [← (invariant T).integral_comp' (fun w => mixed a (dot w y) (dot w x))]
    have h₁ (w : Y) : dot (sphereIsoEquiv T w) y = dot w x := by rw [← hx,dot_iso]
    have h₂ (w : Y) : dot (sphereIsoEquiv T w) x = dot w y := by rw [← hy,dot_iso]
    simp_rw [h₁,h₂]
  have hi (z v : Y) : Integrable (fun w => mixed a (dot w z) (dot w v)) μ := by
    apply ci
    unfold mixed P dP lap dlap g dot
    fun_prop
  have h := mixed_zero a x y
  rw [integral_add (hi x y) (hi y x),he] at h
  linarith

private lemma pair_swap {b : Y × Y → ℝ} (hb : Continuous b) (hf : Integrable f μ) :
    (∫ w, ∫ x, f x * b (w,x) ∂μ ∂μ) = ∫ x, f x * (∫ w, b (w,x) ∂μ) ∂μ := by
  obtain ⟨C,hC⟩ := (isCompact_univ.image hb.norm).bddAbove
  have hi : Integrable (fun p : Y × Y => f p.2 * b p) (μ.prod μ) :=
    (hf.comp_snd μ).mul_bdd hb.aestronglyMeasurable (.of_forall fun p => hC ⟨p,mem_univ _,rfl⟩)
  rw [integral_integral_swap (f := fun w x => f x * b (w,x)) hi]
  simp_rw [integral_const_mul]

lemma operator_inner (hk : Continuous k) (hl : Continuous l) (hf : Integrable f μ) :
    (∫ w, operator k f w * operator l f w ∂μ) =
      ∫ x, f x * (∫ y, f y * (∫ w, k (dot w x) * l (dot w y) ∂μ) ∂μ) ∂μ := by
  have hl' := operator_cont hl hf
  let b (p : Y × Y) := k (dot p.1 p.2) * operator l f p.1
  have hb : Continuous b := by unfold b dot; fun_prop
  have he (w : Y) : operator k f w * operator l f w = ∫ x, f x * b (w,x) ∂μ := by
    unfold b
    simp only [← mul_assoc,integral_mul_const]
    rfl
  have h₁ (x : Y) : (∫ w, b (w,x) ∂μ) =
      ∫ y, f y * (∫ w, k (dot w x) * l (dot w y) ∂μ) ∂μ := by
    let c (p : Y × Y) := k (dot p.1 x) * l (dot p.1 p.2)
    have hc : Continuous c := by unfold c dot; fun_prop
    change _ = ∫ y, f y * (∫ w, c (w,y) ∂μ) ∂μ
    rw [← pair_swap hc hf]
    apply integral_congr_ae
    filter_upwards with w
    unfold b c operator
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    exact mul_left_comm _ _ _
  simp_rw [he,pair_swap hb hf,h₁]

theorem operator_mixed (a : ℝ) (hf : Integrable f μ) :
    (∫ w, operator (P a) f w * operator (dlap a) f w ∂μ) =
      ∫ w, (operator (dP a) f w - operator (P a) f w) * conv a f w ∂μ := by
  let k₀ (t : ℝ) := dP a t - P a t
  have hk : Continuous k₀ := (dP_cont a).sub (P_cont a)
  have he (w : Y) : operator (dP a) f w - operator (P a) f w = operator k₀ f w := by
    unfold operator k₀
    rw [← integral_sub (operator_mul_int (dP_cont a) w hf) (operator_mul_int (P_cont a) w hf)]
    simp_rw [mul_sub]
  have hp (x y : Y) : (∫ w, P a (dot w x) * dlap a (dot w y) ∂μ) =
      ∫ w, k₀ (dot w x) * lap a (dot w y) ∂μ := by
    have hi : Integrable (fun w => P a (dot w x) * dlap a (dot w y)) μ := by
      apply ci
      unfold P dlap dot g
      fun_prop
    have hj : Integrable (fun w => k₀ (dot w x) * lap a (dot w y)) μ := by
      apply ci
      unfold lap dot g
      fun_prop
    rw [← sub_eq_zero,← integral_sub hi hj]
    exact mixed_zero_single a x y
  simp_rw [he]
  change _ = ∫ w, operator k₀ f w * operator (lap a) f w ∂μ
  rw [operator_inner (P_cont a) (dlap_cont a) hf, operator_inner hk (lap_cont a) hf]
  simp_rw [hp]

end GLim.Heat
end
