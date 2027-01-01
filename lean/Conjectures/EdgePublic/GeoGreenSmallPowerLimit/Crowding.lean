import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Packing
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenConvolution

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Real Power
open Finset

variable {n : ℕ} {a L : ℝ} {u : Y → ℝ}

def model (a : ℝ) (n : ℕ) (u : Y → ℝ) (w : Y) :=
  2*conv a u w + n * mass a

lemma conv_zero (a : ℝ) (hu : Integrable u μ) : (∫ w, conv a u w ∂μ) = 0 := by
  unfold conv
  rw [integral_integral_swap (f := fun w y => u y * lap a (dot w y)) (lap_prod a hu)]
  have he (y : Y) : (∫ w, u y * lap a (dot w y) ∂μ) = 0 := by
    simp only [integral_const_mul, dot_comm _ y, lap_zero, mul_zero]
  simp only [he,integral_zero]

lemma model_square (ha : 0 < a) (n : ℕ) (hu : Integrable u μ)
    (hu₂ : Integrable (fun y => u y ^ 2) μ) :
    Integrable (fun w => model a n u w ^ 2) μ ∧
      (∫ w, model a n u w ^ 2 ∂μ) =
        4 * (∫ w, conv a u w ^ 2 ∂μ) + (n * mass a)^2 := by
  have hi := (conv_sq_int ha hu hu₂).const_mul (4:ℝ)
  have hj := (conv_int a hu).const_mul (4*(n*mass a))
  have he : (fun w => model a n u w ^ 2) = fun w =>
      4*conv a u w ^ 2 + 4*(n*mass a)*conv a u w + (n*mass a)^2 := by
    funext w
    unfold model
    ring
  rw [he]
  have hf : Integrable (fun w => 4*conv a u w ^ 2 + 4*(n*mass a)*conv a u w) μ := hi.add hj
  refine ⟨hf.add (integrable_const _),?_⟩
  rw [integral_add hf (integrable_const _), integral_add hi hj, integral_const_mul,
    integral_const_mul,conv_zero a hu]
  simp

lemma model_error (ha : 0 < a) (x : Fin n → Y) (hu : Integrable u μ) :
    Integrable (fun w => |field a x univ w - model a n u w|) μ ∧
    (∫ w, |field a x univ w - model a n u w| ∂μ) ≤ 4 * (∫ y, |V x y - u y| ∂μ) := by
  have hv : Integrable (V x) μ := log_F_int x
  have he : (fun w => |field a x univ w - model a n u w|) =
      fun w => 2*|conv a (V x - u) w| := by
    funext w
    have hg : conv a (V x) w = (field a x univ w - n * mass a)/2 := by
      unfold conv V
      rw [green,g_mass ha]
      rfl
    have hs : conv a (V x - u) w = conv a (V x) w - conv a u w := by
      simp only [conv,Pi.sub_apply,sub_mul]
      exact integral_sub (lap_mul_int a w hv) (lap_mul_int a w hu)
    rw [hs,hg,show ∀ z : ℝ, 2*|z| = |2*z| from fun z => by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)],model]
    congr 1
    ring
  rw [he]
  refine ⟨(conv_int a (hv.sub hu)).abs.const_mul _,?_⟩
  rw [integral_const_mul]
  have h := young_one ha (hv.sub hu)
  simp only [Pi.sub_apply] at h
  linarith

theorem removed (ha : 0 < a) (hL : 0 < L) (x : Fin n → Y)
    (hu : Integrable u μ) (hu₂ : Integrable (fun y => u y ^ 2) μ) :
    (lost a L x).card * mass (3*a/8) ≤
      (16 * (∫ y, u y ^ 2 ∂μ) + (n * mass (a/8))^2)/L +
      8 * (∫ y, |V x y - u y| ∂μ) := by
  have hb : 0 < a/8 := by positivity
  obtain ⟨hi,he⟩ := model_square hb n hu hu₂
  obtain ⟨hj,herr⟩ := model_error hb x hu
  rw [← field_mass (by positivity : 0 < 3*a/8)]
  refine (integral_mono (ci (field_cont _ _ _)) ((hi.div_const L).add (hj.const_mul 2))
    (fun w => lost_scalar hL (lost_point ha x w L).1 (lost_point ha x w L).2
      (field_nonneg _ _ _ _))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hi.div_const L) (hj.const_mul 2),integral_div,integral_const_mul,he]
  exact add_le_add (div_le_div_of_nonneg_right (by linarith [young_two hb hu hu₂]) hL.le)
    (by linarith)

theorem retained (ha : 0 < a) (hL : 0 < L) (x : Fin n → Y)
    (hu : Integrable u μ) (hu₂ : Integrable (fun y => u y ^ 2) μ) :
    (∫ w, field a x (kept a L x) w ^ 2 ∂μ) ≤
      4 * (∫ w, conv a u w ^ 2 ∂μ) + (n * mass a)^2 +
      8*L * (∫ y, |V x y - u y| ∂μ) := by
  obtain ⟨hi,he⟩ := model_square ha n hu hu₂
  obtain ⟨hj,herr⟩ := model_error ha x hu
  refine (integral_mono (ci ((field_cont _ _ _).pow 2)) (hi.add (hj.const_mul (2*L)))
    (fun w => kept_scalar (field_le _ _ _ _) (field_nonneg _ _ _ _) (kept_bound ha hL x w))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi (hj.const_mul _),integral_const_mul,he]
  linarith only [mul_le_mul_of_nonneg_left herr hL.le]

end GLim.Heat
end
