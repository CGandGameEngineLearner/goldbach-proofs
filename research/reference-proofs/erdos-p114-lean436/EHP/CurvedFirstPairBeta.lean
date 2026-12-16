module

public import EHP.CurvedLowDiagonal
public import EHP.RealBetaIntegral

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped Topology

namespace EHP

theorem square_scale_hasDerivAt (τ r : ℝ) :
    HasDerivAt (fun r : ℝ => (τ*r)^2) (2*τ^2*r) r := by
  convert! (((hasDerivAt_id r).const_mul τ).pow 2) using 1; simp; ring

theorem square_scale_image (τ : ℝ) (hτ : 0 < τ) :
    (fun r : ℝ => (τ*r)^2) '' Ioo (0 : ℝ) (1/τ) = Ioo (0 : ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    have ht : 0 < τ*r := mul_pos hτ hr.1
    have ht1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hr.2]
    exact ⟨sq_pos_of_pos ht, by nlinarith⟩
  · intro hy
    have hg : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy.1
    have hg1 : Real.sqrt y < 1 := by nlinarith [Real.sq_sqrt hy.1.le, hy.2]
    refine ⟨Real.sqrt y/τ, ⟨div_pos hg hτ, (div_lt_div_iff_of_pos_right hτ).mpr hg1⟩, ?_⟩
    dsimp only
    rw [mul_div_cancel₀ _ hτ.ne', Real.sq_sqrt hy.1.le]

theorem square_scale_injOn (τ : ℝ) (hτ : 0 < τ) :
    InjOn (fun r : ℝ => (τ*r)^2) (Ioo (0 : ℝ) (1/τ)) := by
  intro r hr s hs he
  have hh := (sq_eq_sq₀ (mul_nonneg hτ.le hr.1.le) (mul_nonneg hτ.le hs.1.le)).mp he
  exact mul_left_cancel₀ hτ.ne' hh

theorem square_scale_beta_kernel (τ x r : ℝ) (hτ : 0 < τ)
    (hr : r ∈ Ioo (0 : ℝ) (1/τ)) :
    |2*τ^2*r| *((τ*r)^2)^(x/2-1)*(1-(τ*r)^2)^((1 : ℝ)/2-1) =
      (2*τ^x)*(r^(x-1)/Real.sqrt (1-(τ*r)^2)) := by
  have ht : 0 < τ*r := mul_pos hτ hr.1
  have hr0 : 0 < r := hr.1
  have ht1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hr.2]
  have hd : 0 ≤ 1-(τ*r)^2 := by nlinarith
  have hp : ((τ*r)^2)^(x/2-1) = τ^(x-2)*r^(x-2) := by
    rw [← Real.rpow_natCast_mul ht.le 2]
    norm_num only [Nat.cast_ofNat]
    rw [show 2*(x/2-1) = x-2 by ring, Real.mul_rpow hτ.le hr.1.le]
  have hpτ : τ^2*τ^(x-2) = τ^x := by
    rw [← Real.rpow_two, ← Real.rpow_add hτ]
    congr 1
    ring
  have hpr : r*r^(x-2) = r^(x-1) := by
    calc
      _ = r^(1 : ℝ)*r^(x-2) := by rw [Real.rpow_one]
      _ = r^(x-1) := by rw [← Real.rpow_add hr.1]; congr 1; ring
  rw [abs_of_pos (by positivity), hp,
    show (1 : ℝ)/2-1 = -(1/2) by norm_num, Real.rpow_neg hd,
    ← Real.sqrt_eq_rpow]
  calc
    _ = 2*(τ^2*τ^(x-2))*(r*r^(x-2))/Real.sqrt (1-(τ*r)^2) := by ring
    _ = _ := by rw [hpτ, hpr]; ring

/-- The beta factor in the signed first-pair contribution is the exact
integral on the complete curved radial interval, with both singular
endpoints justified by change of variables. -/
theorem curved_first_pair_beta_integral (τ x : ℝ) (hτ : 0 < τ) (hx : 0 < x) :
    IntegrableOn (fun r : ℝ => r^(x-1)/Real.sqrt (1-(τ*r)^2)) (Ioo 0 (1/τ)) ∧
      (∫ r in Ioo (0 : ℝ) (1/τ), r^(x-1)/Real.sqrt (1-(τ*r)^2)) =
        τ^(-x)/2*realBetaIntegral (x/2) (1/2) := by
  let w : ℝ → ℝ := fun r => r^(x-1)/Real.sqrt (1-(τ*r)^2)
  let b : ℝ → ℝ := fun y => y^(x/2-1)*(1-y)^((1 : ℝ)/2-1)
  have hb : IntegrableOn b (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (realBetaIntegral_convergent (x/2) (1/2) (by positivity) (by norm_num))
  have hj : IntegrableOn (fun r => |2*τ^2*r| • b ((τ*r)^2)) (Ioo 0 (1/τ)) := by
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ioo (0 : ℝ) (1/τ)) measurableSet_Ioo
      (fun r _ => (square_scale_hasDerivAt τ r).hasDerivWithinAt)
      (square_scale_injOn τ hτ) b).mp
    rw [square_scale_image τ hτ]
    exact hb
  have hscaled : IntegrableOn (fun r => (2*τ^x)*w r) (Ioo 0 (1/τ)) := by
    apply hj.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    dsimp only [b, w, smul_eq_mul]
    simpa only [← mul_assoc] using square_scale_beta_kernel τ x r hτ hr
  have hc : 2*τ^x ≠ 0 := by positivity
  have hi : IntegrableOn w (Ioo 0 (1/τ)) := by
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc) w).mp hscaled
  refine ⟨hi, ?_⟩
  have hh := integral_image_eq_integral_abs_deriv_smul
    (s := Ioo (0 : ℝ) (1/τ)) measurableSet_Ioo
    (fun r _ => (square_scale_hasDerivAt τ r).hasDerivWithinAt)
    (square_scale_injOn τ hτ) b
  rw [square_scale_image τ hτ] at hh
  have he : realBetaIntegral (x/2) (1/2) =
      (2*τ^x)*(∫ r in Ioo (0 : ℝ) (1/τ), w r) := by
    rw [realBetaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    change (∫ y in Ioo (0 : ℝ) 1, b y) = _
    rw [hh, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro r hr
    dsimp only [b, w, smul_eq_mul]
    simpa only [← mul_assoc] using square_scale_beta_kernel τ x r hτ hr
  rw [Real.rpow_neg hτ.le]
  dsimp only [w] at he
  simp only [mul_pow] at he
  field_simp [(Real.rpow_pos_of_pos hτ x).ne']
  nlinarith only [he]

end EHP
