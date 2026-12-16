module

public import EHP.HypergeometricRegularization
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace EHP

theorem euler_substitution_derivative (s t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => s * t / (1 - t)) (s / (1 - t) ^ 2) t := by
  convert! ((hasDerivAt_id t).const_mul s).div
    ((hasDerivAt_id t).const_sub 1) (sub_pos.mpr ht.2).ne' using 1
  congr 1
  ring

theorem euler_substitution_injOn (s : ℝ) (hs : 0 < s) :
    InjOn (fun t : ℝ => s * t / (1 - t)) (Ioo 0 1) := by
  intro t ht u hu h
  have H := (div_eq_div_iff (sub_pos.mpr ht.2).ne' (sub_pos.mpr hu.2).ne').mp h
  have he : s * t = s * u := by nlinarith [H]
  exact mul_left_cancel₀ hs.ne' he

theorem euler_substitution_image (s : ℝ) (hs : 0 < s) :
    (fun t : ℝ => s * t / (1 - t)) '' Ioo 0 1 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact div_pos (mul_pos hs ht.1) (sub_pos.mpr ht.2)
  · intro hy
    have hsy : 0 < s + y := add_pos hs hy
    refine ⟨y / (s + y), ⟨div_pos hy hsy, (div_lt_one hsy).mpr (by linarith)⟩, ?_⟩
    have hd : 1 - y / (s + y) ≠ 0 := by
      exact (sub_pos.mpr ((div_lt_one hsy).mpr (by linarith))).ne'
    field_simp [hs.ne', hsy.ne', hd]
    ring

theorem euler_substitution_kernel (a s t : ℝ) (hs : 0 < s)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    |s / (1 - t) ^ 2| * regularizedEulerKernel a s (s * t / (1 - t)) =
      s ^ (1 - 2 * a) * (t ^ (-a) * (1 - t) ^ (2 * a - 2)) := by
  have hd : 0 < 1 - t := sub_pos.mpr ht.2
  have hsy : s + s * t / (1 - t) = s / (1 - t) := by
    field_simp
    ring
  have hr (x : ℝ) (hx : 0 ≤ x) : (x / (1 - t)) ^ (-a) = x ^ (-a) * (1 - t) ^ a := by
    rw [Real.div_rpow hx hd.le, Real.rpow_neg hd.le, div_inv_eq_mul]
  rw [abs_of_pos (div_pos hs (sq_pos_of_pos hd)), regularizedEulerKernel, hsy,
    hr (s * t) (mul_nonneg hs.le ht.1.le), hr s hs.le,
    Real.mul_rpow hs.le ht.1.le]
  have he₁ : s ^ (1 - 2 * a) = s * (s ^ (-a) * s ^ (-a)) := by
    rw [← Real.rpow_add hs, mul_comm s, ← Real.rpow_add_one hs.ne']
    congr 1
    ring
  have he₂ : (1 - t) ^ (2 * a - 2) =
      ((1 - t) ^ a * (1 - t) ^ a) / (1 - t) ^ 2 := by
    rw [Real.rpow_sub hd, Real.rpow_two, ← Real.rpow_add hd]
    congr 2
    ring
  rw [he₁, he₂]
  ring

theorem regularizedEulerKernel_integrable_Ioi (a s : ℝ)
    (ha : 1 / 2 < a) (ha1 : a < 1) (hs : 0 < s) :
    IntegrableOn (regularizedEulerKernel a s) (Ioi 0) := by
  rw [← euler_substitution_image s hs]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t ht => (euler_substitution_derivative s t ht).hasDerivWithinAt)
    (euler_substitution_injOn s hs) (regularizedEulerKernel a s)).mpr
  have hb := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    (realBetaIntegral_convergent (1 - a) (2 * a - 1) (by linarith) (by linarith))
  apply (hb.const_mul (s ^ (1 - 2 * a))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simpa only [smul_eq_mul, show 1 - a - 1 = -a by ring,
    show 2 * a - 1 - 1 = 2 * a - 2 by ring] using (euler_substitution_kernel a s t hs ht).symm

theorem regularizedEulerKernel_integral_Ioi (a s : ℝ)
    (_ha : 1 / 2 < a) (_ha1 : a < 1) (hs : 0 < s) :
    (∫ y in Ioi (0 : ℝ), regularizedEulerKernel a s y) =
      s ^ (1 - 2 * a) * realBetaIntegral (1 - a) (2 * a - 1) := by
  rw [← euler_substitution_image s hs,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun t ht => (euler_substitution_derivative s t ht).hasDerivWithinAt)
      (euler_substitution_injOn s hs)]
  have he : (∫ t in Ioo (0 : ℝ) 1,
      |s / (1 - t) ^ 2| • regularizedEulerKernel a s (s * t / (1 - t))) =
      ∫ t in Ioo (0 : ℝ) 1,
        s ^ (1 - 2 * a) * (t ^ (-a) * (1 - t) ^ (2 * a - 2)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    exact euler_substitution_kernel a s t hs ht
  rw [he, integral_const_mul, realBetaIntegral,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  congr 2
  funext t
  rw [show 1 - a - 1 = -a by ring, show 2 * a - 1 - 1 = 2 * a - 2 by ring]

end EHP
