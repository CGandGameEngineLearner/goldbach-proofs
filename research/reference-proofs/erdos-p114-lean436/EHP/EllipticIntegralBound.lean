module

public import EHP.CosineDenominatorIntegral
public import EHP.ExponentialDenominatorIntegral
public import EHP.EllipticEnergyDensity

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

theorem lintegral_sin_sq_div_affine_cos (a b : ℝ) (hab : |b| < a) :
    (∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal ((Real.sin θ)^2/(a-b*Real.cos θ))) =
        ENNReal.ofReal (Real.pi/(a+Real.sqrt (a^2-b^2))) := by
  have hc : Continuous (fun θ : ℝ => (Real.sin θ)^2/(a-b*Real.cos θ)) :=
    (show Continuous (fun θ : ℝ => (Real.sin θ)^2) from by fun_prop).div
      (by fun_prop) (fun θ => (affine_cos_pos a b θ hab).ne')
  have hi := hc.continuousOn.integrableOn_Icc (a := (0 : ℝ)) (b := Real.pi) (μ := volume)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
      (fun θ => div_nonneg (sq_nonneg _) (affine_cos_pos a b θ hab).le)),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_sin_sq_div_affine_cos a b hab]

theorem elliptic_cosine_denominator (t y : ℝ) (ht : 0 < t) :
    |t-1| < (1+t)*Real.cosh y := by
  have h : |t-1| < 1+t := abs_lt.mpr (by constructor <;> linarith)
  exact h.trans_le (by nlinarith [Real.one_le_cosh y])

theorem elliptic_sqrt_denominator_upper (t y : ℝ) (ht : 0 < t) (hy : 0 < y) :
    (1+t)*Real.cosh y +
      Real.sqrt (((1+t)*Real.cosh y)^2-(t-1)^2) ≤
        (1+t)*Real.exp y+2*Real.sqrt t := by
  have hs : 0 ≤ Real.sinh y := (Real.sinh_pos_iff.mpr hy).le
  have hsq := Real.sq_sqrt ht.le
  have hc := Real.cosh_sq_sub_sinh_sq y
  have hu : Real.sqrt (((1+t)*Real.cosh y)^2-(t-1)^2) ≤
      (1+t)*Real.sinh y+2*Real.sqrt t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have he : ((1+t)*Real.sinh y+2*Real.sqrt t)^2 -
        (((1+t)*Real.cosh y)^2-(t-1)^2) =
          4*(1+t)*Real.sinh y*Real.sqrt t := by
      linear_combination 4*hsq - (1+t)^2*hc
    have hh : 0 ≤ 4*(1+t)*Real.sinh y*Real.sqrt t := by positivity
    linarith
  calc
    _ ≤ (1+t)*Real.cosh y+((1+t)*Real.sinh y+2*Real.sqrt t) := by linarith
    _ = _ := by rw [← Real.cosh_add_sinh]; ring

theorem elliptic_inner_integral_lower (t y : ℝ) (ht : 0 < t) (hy : 0 < y) :
    ENNReal.ofReal (t*Real.pi/(1+t)) *
        ENNReal.ofReal (1/(Real.exp y+2*Real.sqrt t/(1+t))) ≤
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (t*(Real.sin θ)^2 /
          ((1+t)*Real.cosh y+(1-t)*Real.cos θ)) := by
  have hab := elliptic_cosine_denominator t y ht
  have he (θ : ℝ) :
      t*(Real.sin θ)^2/((1+t)*Real.cosh y+(1-t)*Real.cos θ) =
        t*((Real.sin θ)^2/((1+t)*Real.cosh y-(t-1)*Real.cos θ)) := by ring
  simp_rw [he, ENNReal.ofReal_mul ht.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sin_sq_div_affine_cos _ _ hab,
    ← ENNReal.ofReal_mul ht.le,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ t*Real.pi/(1+t))]
  apply ENNReal.ofReal_le_ofReal
  have hd : 0 < (1+t)*Real.cosh y+
      Real.sqrt (((1+t)*Real.cosh y)^2-(t-1)^2) := by
    have hc := Real.cosh_pos y
    positivity
  have hbound := div_le_div_of_nonneg_left (by positivity : 0 ≤ t*Real.pi) hd
    (elliptic_sqrt_denominator_upper t y ht hy)
  have ht1 : 1+t ≠ 0 := by positivity
  have he2 : (t*Real.pi/(1+t))*(1/(Real.exp y+2*Real.sqrt t/(1+t))) =
      t*Real.pi/((1+t)*Real.exp y+2*Real.sqrt t) := by
    field_simp
  rw [he2]
  simpa only [mul_div_assoc] using hbound

theorem elliptic_double_integral_lower (t : ℝ) (ht : 0 < t) :
    ENNReal.ofReal (t*Real.pi/(1+t+Real.sqrt t)) ≤
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (t*(Real.sin θ)^2 /
          ((1+t)*Real.cosh y+(1-t)*Real.cos θ)) := by
  let σ : ℝ := 2*Real.sqrt t/(1+t)
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hm := lintegral_mono_ae (μ := volume.restrict (Ioi (0 : ℝ))) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact elliptic_inner_integral_lower t y ht hy)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hm
  have hbase := lintegral_exponential_denominator_lower σ hσ
  have hscale : ENNReal.ofReal (t*Real.pi/(1+t)) * ENNReal.ofReal (1/(1+σ/2)) ≤
      ENNReal.ofReal (t*Real.pi/(1+t)) *
        ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (1/(Real.exp y+σ)) := by
    simpa only [mul_comm] using mul_le_mul_left hbase (ENNReal.ofReal (t*Real.pi/(1+t)))
  have htotal := le_trans hscale hm
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ t*Real.pi/(1+t))] at htotal
  have he : (t*Real.pi/(1+t))*(1/(1+σ/2)) = t*Real.pi/(1+t+Real.sqrt t) := by
    dsimp [σ]
    have ht1 : 1+t ≠ 0 := by positivity
    field_simp

  rwa [he] at htotal

end EHP
