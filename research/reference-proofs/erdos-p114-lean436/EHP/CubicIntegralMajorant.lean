module

public import EHP.CubicMajorantCertificate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace EHP

/-- A polynomial majorant for the combined cubic integrand. Keeping the
two terms together cancels their linear terms at the origin. -/
theorem cubic_integrand_polynomial_bound (u A : ℝ) (hu : 0≤u) (hu1 : u≤5/7)
    (hA : 0≤A) (hA3 : A^3*(1-u)^2*(1+u)=1) :
    3*A+1/(1+u)≤cubicIntegralMajorant u := by
  have hm : 0<1-u := by linarith
  have hp : 0<1+u := by linarith
  have hQ : 4≤cubicIntegralMajorant u := by
    unfold cubicIntegralMajorant
    have hrest : 0≤8/3*u^2+8/27*u^3+7/2*u^4 := by positivity
    linarith
  let V := cubicIntegralMajorant u*(1+u)-1
  have hV : 0≤V := by dsimp only [V]; nlinarith
  have hcert := cubic_integrand_majorant_certificate u hu hu1
  have hpow : A^3≤(V/(3*(1+u)))^3 := by
    rw [div_pow,le_div_iff₀ (pow_pos (by positivity : 0<3*(1+u)) 3)]
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hm)).mp
    calc
      A^3*(3*(1+u))^3*(1-u)^2=27*(1+u)^2*(A^3*(1-u)^2*(1+u)) := by ring
      _=27*(1+u)^2 := by rw [hA3,mul_one]
      _≤V^3*(1-u)^2 := hcert
  have hbound : A≤V/(3*(1+u)) :=
    (pow_le_pow_iff_left₀ hA (div_nonneg hV (by positivity)) (by norm_num : (3:ℕ)≠0)).mp hpow
  have he : 3*(V/(3*(1+u)))+1/(1+u)=cubicIntegralMajorant u := by
    dsimp only [V]
    field_simp
    ring
  linarith

def cubicComparisonIntegrand (u : ℝ) : ℝ :=
  3*((1-u)^2*(1+u))^(-(1/3:ℝ))+1/(1+u)

theorem cubic_comparison_integrand_bound (u : ℝ) (hu : 0≤u) (hu1 : u≤5/7) :
    cubicComparisonIntegrand u≤cubicIntegralMajorant u := by
  have hD : 0<(1-u)^2*(1+u) :=
    mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
  apply cubic_integrand_polynomial_bound u _ hu hu1 (rpow_nonneg hD.le _)
  have he : (((1-u)^2*(1+u))^(-(1/3:ℝ)))^3=((1-u)^2*(1+u))⁻¹ := by
    rw [←rpow_mul_natCast hD.le]
    norm_num [rpow_neg_one]
  rw [he,mul_assoc,inv_mul_cancel₀ hD.ne']

theorem cubicIntegralMajorant_mono (u v : ℝ) (hu : 0≤u) (huv : u≤v) :
    cubicIntegralMajorant u≤cubicIntegralMajorant v := by
  unfold cubicIntegralMajorant
  gcongr

theorem integral_cubic_polynomial_majorant :
    (∫ t in (0:ℝ)..(Real.pi/2), cubicIntegralMajorant ((5/7)*Real.cos t))<8 := by
  have hcos2 : (∫ t in (0:ℝ)..(Real.pi/2), Real.cos t^2)=Real.pi/4 := by
    rw [integral_cos_sq]
    simp
    ring
  have hcos3 : (∫ t in (0:ℝ)..(Real.pi/2), Real.cos t^3)=2/3 := by
    rw [integral_cos_pow_three]
    norm_num
  have hcos4 : (∫ t in (0:ℝ)..(Real.pi/2), Real.cos t^4)=3*Real.pi/16 := by
    rw [show (4:ℕ)=2+2 from rfl,integral_cos_pow,hcos2]
    simp
    ring
  have hi (k : ℕ) : IntervalIntegrable (fun t : ℝ => Real.cos t^k)
      volume 0 (Real.pi/2) := (Real.continuous_cos.pow k).intervalIntegrable _ _
  have he : (fun t : ℝ => cubicIntegralMajorant ((5/7)*Real.cos t))=
      fun t => 4+(8/3*(5/7)^2)*Real.cos t^2+
        (8/27*(5/7)^3)*Real.cos t^3+(7/2*(5/7)^4)*Real.cos t^4 := by
    funext t
    unfold cubicIntegralMajorant
    ring
  rw [he,intervalIntegral.integral_add
    ((intervalIntegrable_const.add ((hi 2).const_mul _)).add ((hi 3).const_mul _))
    ((hi 4).const_mul _),
    intervalIntegral.integral_add (intervalIntegrable_const.add ((hi 2).const_mul _))
      ((hi 3).const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const ((hi 2).const_mul _)]
  simp only [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    hcos2,hcos3,hcos4,sub_zero,smul_eq_mul]
  nlinarith [Real.pi_lt_d4]

theorem continuous_cubic_comparison_integrand_cos (c : ℝ) (hc : 0≤c) (hc1 : c<1) :
    Continuous (fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t)) := by
  have hm (t : ℝ) : 0<1-c*Real.cos t := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t) hc]
  have hp (t : ℝ) : 0<1+c*Real.cos t := by
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hc]
  have hD (t : ℝ) : 0<(1-c*Real.cos t)^2*(1+c*Real.cos t) :=
    mul_pos (sq_pos_of_pos (hm t)) (hp t)
  unfold cubicComparisonIntegrand
  apply Continuous.add
  · apply Continuous.const_mul
    apply Continuous.rpow_const (by fun_prop)
    intro t
    exact Or.inl (hD t).ne'
  · exact continuous_const.div (by fun_prop) (fun t => (hp t).ne')

theorem cubic_comparison_integral_lt_eight (c : ℝ) (hc : 0≤c) (hc1 : c≤5/7) :
    (∫ t in (0:ℝ)..(Real.pi/2), cubicComparisonIntegrand (c*Real.cos t))<8 := by
  have hi : IntervalIntegrable (fun t : ℝ => cubicComparisonIntegrand (c*Real.cos t))
      volume 0 (Real.pi/2) :=
    (continuous_cubic_comparison_integrand_cos c hc (by linarith)).intervalIntegrable _ _
  have hmajor : IntervalIntegrable (fun t : ℝ => cubicIntegralMajorant ((5/7)*Real.cos t))
      volume 0 (Real.pi/2) := by
    apply Continuous.intervalIntegrable
    unfold cubicIntegralMajorant
    fun_prop
  apply lt_of_le_of_lt (intervalIntegral.integral_mono_on
    (by positivity : (0:ℝ)≤Real.pi/2) hi hmajor ?_) integral_cubic_polynomial_majorant
  intro t ht
  have hcos : 0≤Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,ht.1],ht.2⟩
  have hct : 0≤c*Real.cos t := mul_nonneg hc hcos
  have hct1 : c*Real.cos t≤5/7 :=
    (by simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one t) hc : c*Real.cos t≤c).trans hc1
  exact (cubic_comparison_integrand_bound _ hct hct1).trans
    (cubicIntegralMajorant_mono _ _ hct (mul_le_mul_of_nonneg_right hc1 hcos))

end EHP
