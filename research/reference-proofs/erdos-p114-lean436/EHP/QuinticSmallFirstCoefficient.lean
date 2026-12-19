module

public import EHP.CubeRootSineIntegral
public import EHP.QuinticPhaseScaling

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace EHP

private theorem unit_abs_mul {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a*b| ≤ 1 := by
  simpa only [abs_mul,one_mul] using
    (mul_le_mul ha hb (abs_nonneg b) zero_le_one : |a| * |b| ≤ 1*1)

private theorem unit_abs_pow {a : ℝ} (ha : |a| ≤ 1) (k : ℕ) : |a^k| ≤ 1 := by
  simpa only [abs_pow,one_pow] using pow_le_pow_left₀ (abs_nonneg a) ha k

private theorem first_coefficient_error (α β f θ h : ℝ) (hf : f∈Icc (0:ℝ) 1)
    (hh : |h| ≤ 1) :
    cubicPhaseTest 5 α β 0 1 θ h - 8*f ≤ cubicPhaseTest 5 α β f 1 θ h := by
  let y := Real.sin (5*θ+α)
  let j := Real.sin (3*θ+α)
  let c := Real.sin (2*θ+α+β)
  let s := Real.sin (2*θ)
  let k := Real.cos (2*θ)
  have hy : |y| ≤ 1 := Real.abs_sin_le_one _
  have hj : |j| ≤ 1 := Real.abs_sin_le_one _
  have hc : |c| ≤ 1 := Real.abs_sin_le_one _
  have hs : |s| ≤ 1 := Real.abs_sin_le_one _
  have hk : |k| ≤ 1 := Real.abs_cos_le_one _
  have hfu : |f| ≤ 1 := by simpa only [abs_of_nonneg hf.1] using hf.2
  have h₁ := (abs_le.mp (unit_abs_mul (unit_abs_mul (unit_abs_pow hfu 2) hy)
    (unit_abs_pow hj 3))).1
  have h₂ := (abs_le.mp (unit_abs_mul (unit_abs_mul (unit_abs_mul hh hs) hy) hc)).1
  have h₃ := (abs_le.mp (unit_abs_mul (unit_abs_mul (unit_abs_pow hh 2) hfu)
    (unit_abs_pow hj 2))).2
  have h₄ := (abs_le.mp (unit_abs_mul (unit_abs_pow hh 4) hk)).1
  let e := 4/27*(f^2*y*j^3) + 2*(h*s*y*c) + h^2*f*s^2 - 4/3*(h^2*f*j^2) + 4*(h^4*k)
  have he : -8 ≤ e := by
    dsimp only [e]
    linarith only [h₁,h₂,h₃,h₄,mul_nonneg (mul_nonneg (sq_nonneg h) hf.1) (sq_nonneg s)]
  have heq : cubicPhaseTest 5 α β f 1 θ h = cubicPhaseTest 5 α β 0 1 θ h + f*e := by
    norm_num [e,y,j,c,s,k,cubicPhaseTest]
    ring
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left he hf.1]

theorem quintic_zero_first_coefficient_factor (α β θ h : ℝ) :
    let c := Real.sin (2*θ+α+β)
    let t := c*Real.cos (5*θ+α)
    cubicPhaseTest 5 α β 0 1 θ h = (|c|+t-2*h^3)*(|c|-t+2*h^3) := by
  dsimp only
  unfold cubicPhaseTest
  norm_num
  rw [show (|Real.sin (2*θ+α+β)|+Real.sin (2*θ+α+β)*Real.cos (5*θ+α)-2*h^3)*
      (|Real.sin (2*θ+α+β)|-Real.sin (2*θ+α+β)*Real.cos (5*θ+α)+2*h^3) =
      |Real.sin (2*θ+α+β)|^2 - (2*h^3-Real.sin (2*θ+α+β)*Real.cos (5*θ+α))^2 by ring,
    sq_abs]
  linear_combination (Real.sin (2*θ+α+β))^2 * Real.sin_sq_add_cos_sq (5*θ+α)

private theorem cube_difference (a b : ℝ) (h : b≤a) : (a-b)^3 ≤ 4*(a^3-b^3) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (a+b))]

/-- Removing a margin of width η at each end of the unperturbed interval
leaves positive discriminant whenever 8f ≤ η⁶/4. -/
theorem quintic_height_width_of_small_first (α β f θ η : ℝ) (hf : f∈Icc (0:ℝ) 1)
    (hη : 0<η) (herr : 8*f ≤ η^6/4) :
    ENNReal.ofReal (absSinCubeRoot (2*θ+α+β)-2*η) ≤
      ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0 := by
  let c := Real.sin (2*θ+α+β)
  let r := |c|
  let t := c*Real.cos (5*θ+α)
  have hr : 0≤r := abs_nonneg _
  have hr₁ : r≤1 := Real.abs_sin_le_one _
  have ht : |t|≤r := by
    dsimp [t,r]
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (5*θ+α)) (abs_nonneg c)
  let a := ((r+t)/2)^(1/3:ℝ)
  let b := ((r-t)/2)^(1/3:ℝ)
  have hp : 0≤(r+t)/2 := by linarith only [(abs_le.mp ht).1]
  have hm : 0≤(r-t)/2 := by linarith only [(abs_le.mp ht).2]
  have ha : 0≤a := Real.rpow_nonneg hp _
  have hb : 0≤b := Real.rpow_nonneg hm _
  have ha₃ : a^3=(r+t)/2 := cube_of_rpow_third hp
  have hb₃ : b^3=(r-t)/2 := cube_of_rpow_third hm
  have cubeMono := Odd.strictMono_pow (R:=ℝ) (show Odd 3 from by decide)
  have ha₁ : a≤1 := by
    apply cubeMono.le_iff_le.mp
    rw [ha₃]
    linarith only [(abs_le.mp ht).2,hr₁]
  have hb₁ : b≤1 := by
    apply cubeMono.le_iff_le.mp
    rw [hb₃]
    linarith only [(abs_le.mp ht).1,hr₁]
  have hw : absSinCubeRoot (2*θ+α+β)≤a+b := by
    apply cubeMono.le_iff_le.mp
    change (r^(1/3:ℝ))^3≤(a+b)^3
    rw [cube_of_rpow_third hr]
    nlinarith only [ha₃,hb₃,mul_nonneg (sq_nonneg a) hb,mul_nonneg ha (sq_nonneg b)]
  let S := Ioo (-b+η) (a-η)
  have inside (h : ℝ) (hh : h∈S) : 0<cubicPhaseTest 5 α β f 1 θ h := by
    rcases hh with ⟨hlo,hhi⟩
    have hpu : η^3 < (a-h)^3 := cubeMono (by linarith only [hhi])
    have hpl : η^3 < (h-(-b))^3 := cubeMono (by linarith only [hlo])
    have hd₁ := cube_difference a h (by linarith only [hhi,hη])
    have hd₂ := cube_difference h (-b) (by linarith only [hlo,hη])
    have hx : η^3/2 < r+t-2*h^3 := by nlinarith only [hpu,hd₁,ha₃]
    have hy : η^3/2 < r-t+2*h^3 := by nlinarith only [hpl,hd₂,hb₃]
    have h₀ : 0 < η^3/2 := by positivity
    have hprod := mul_lt_mul_of_pos_right hx (lt_trans h₀ hy)
    have hprod' := mul_lt_mul_of_pos_left hy h₀
    have hlarge : η^6/4 < cubicPhaseTest 5 α β 0 1 θ h := by
      rw [quintic_zero_first_coefficient_factor]
      change η^6/4 < (r+t-2*h^3)*(r-t+2*h^3)
      nlinarith only [hprod,hprod']
    have hu : |h|≤1 := abs_le.mpr ⟨by linarith only [hlo,hη,hb₁],
      by linarith only [hhi,hη,ha₁]⟩
    linarith only [hlarge, herr, first_coefficient_error α β f θ h hf hu]
  have harea : (∫⁻ h : ℝ, S.indicator (fun _ => (1:ℝ≥0∞)) h) ≤
      ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f 1 θ h then (1:ℝ≥0∞) else 0 := by
    apply lintegral_mono
    intro h
    by_cases hh : h∈S
    · simp [hh,inside h hh]
    · simp [hh]
  rw [show S=Ioo (-b+η) (a-η) from rfl,lintegral_indicator_const measurableSet_Ioo,
    one_mul, Real.volume_Ioo] at harea
  exact (ENNReal.ofReal_le_ofReal (by linarith only [hw])).trans harea

/-- The second normalized area bound holds throughout an interval of
coefficient magnitudes, uniformly in both phases. -/
theorem quintic_phase_area_small_first (α β f : ℝ) (hf : f ∈ Icc (0:ℝ) (1/10^21)) :
    ENNReal.ofReal (5/2) < quinticPhaseArea α β f 1 := by
  let η := (1/1500 : ℝ)
  have hη : 0<η := by norm_num [η]
  have herror : 8*f≤η^6/4 := by dsimp [η]; linarith only [hf.2]
  have hf' : f∈Icc (0:ℝ) 1 := ⟨hf.1, hf.2.trans (by norm_num)⟩
  let W := fun θ : ℝ => absSinCubeRoot (2*θ+α+β)-2*η
  have hW : Continuous W :=
    (continuous_absSinCubeRoot.comp (by fun_prop : Continuous (fun θ : ℝ => 2*θ+α+β))).sub continuous_const
  have Wpos : Continuous (fun θ => max (W θ) 0) := hW.max continuous_const
  have hbound : (∫⁻ θ in Icc (0:ℝ) Real.pi, ENNReal.ofReal (max (W θ) 0)) ≤
      quinticPhaseArea α β f 1 := by
    unfold quinticPhaseArea
    apply lintegral_mono
    intro θ
    change ENNReal.ofReal (max (W θ) 0) ≤ _
    by_cases hn : 0 ≤ W θ
    · rw [max_eq_left hn]
      exact quintic_height_width_of_small_first α β f θ η hf' hη herror
    · rw [max_eq_right (le_of_not_ge hn), ENNReal.ofReal_zero]
      exact bot_le
  rw [←ofReal_integral_eq_lintegral_ofReal Wpos.integrableOn_Icc
    (Filter.Eventually.of_forall (fun θ => le_max_right (W θ) 0)),
    integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le Real.pi_pos.le] at hbound
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) Real.pi_pos.le
    (hW.intervalIntegrable _ _) (Wpos.intervalIntegrable _ _) (fun θ _ => le_max_left (W θ) 0)
  refine ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0:ℝ)≤5/2)).mpr
    (lt_of_lt_of_le ?_ hmono)).trans_le hbound
  change 5/2 < ∫ θ in (0:ℝ)..Real.pi, absSinCubeRoot (2*θ+α+β) - 2*η
  have hiF : IntervalIntegrable (fun θ : ℝ => absSinCubeRoot (2*θ+α+β)) volume 0 Real.pi :=
    (continuous_absSinCubeRoot.comp (by fun_prop : Continuous (fun θ : ℝ => 2*θ+α+β))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hiF (g:=fun _ : ℝ => 2*η) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp_rw [add_assoc]
  dsimp [η]
  linarith only [quintic_sine_width_integral (α+β),Real.pi_lt_d2]

end EHP
