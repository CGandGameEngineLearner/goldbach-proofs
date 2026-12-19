module

public import EHP.CurvedRayWeight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

noncomputable section

open Real Complex Set MeasureTheory Filter
open scoped Topology

namespace EHP

theorem arcsin_linear_upper (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.arcsin y ≤ Real.pi/2*y := by
  have hh := Real.mul_le_sin (Real.arcsin_nonneg.mpr hy) (Real.arcsin_le_pi_div_two y)
  rw [Real.sin_arcsin (by linarith) hy1] at hh
  have h2 : 2*Real.arcsin y ≤ y*Real.pi := by
    apply (div_le_iff₀ Real.pi_pos).mp
    simpa only [div_mul_eq_mul_div] using hh
  nlinarith

theorem curved_phase_error (m y : ℝ) (hy : 0 ≤ y) (hy1 : y < 1) :
    ‖Complex.exp (Complex.I*((m*Real.arcsin y : ℝ) : ℂ)) /
        (Real.sqrt (1-y^2) : ℂ) - 1‖ ≤
      (1+Real.pi*|m|/2)*y/Real.sqrt (1-y^2) := by
  let g : ℝ := Real.sqrt (1-y^2)
  let e : ℂ := Complex.exp (Complex.I*((m*Real.arcsin y : ℝ) : ℂ))
  have hd : 0 < 1-y^2 := by nlinarith
  have hg : 0 < g := Real.sqrt_pos.mpr hd
  have hg1 : g ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg y])
  have hg2 : g^2 = 1-y^2 := Real.sq_sqrt hd.le
  have hgap : 1-g ≤ y := by nlinarith [mul_nonneg hy (sub_nonneg.mpr hy1.le)]
  have hphase : ‖e-1‖ ≤ |m| *Real.arcsin y := by
    have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x := m*Real.arcsin y)
    simpa only [e, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.arcsin_nonneg.mpr hy)] using hh
  have hphase' : ‖e-1‖ ≤ Real.pi*|m|/2*y :=
    hphase.trans (by nlinarith [mul_le_mul_of_nonneg_left (arcsin_linear_upper y hy hy1.le) (abs_nonneg m)])
  have he : e/(g : ℂ)-1 = (e-1)/(g : ℂ)+((1-g : ℝ) : ℂ)/(g : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hg.ne']
    ring
  change ‖e/(g : ℂ)-1‖ ≤ (1+Real.pi*|m|/2)*y/g
  rw [he]
  calc
    _ ≤ ‖(e-1)/(g : ℂ)‖+‖((1-g : ℝ) : ℂ)/(g : ℂ)‖ := norm_add_le _ _
    _ = (‖e-1‖+(1-g))/g := by
      simp only [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hg,
        abs_of_nonneg (sub_nonneg.mpr hg1)]
      ring
    _ ≤ _ := (div_le_div_iff_of_pos_right hg).mpr (by nlinarith)

def curvedRayIntegrand (τ v m r : ℝ) : ℂ :=
  Complex.exp (Complex.I*((m*Real.arcsin (τ*r) : ℝ) : ℂ)) *
    ((r^(-1-v) : ℝ) : ℂ) / (Real.sqrt (1-(τ*r)^2) : ℂ)

theorem curvedRayIntegrand_error_bound (τ v m r : ℝ)
    (hτ : 0 < τ) (hr : 0 < r) (hrt : r < 1/τ) :
    ‖curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ)‖ ≤
      (1+Real.pi*|m|/2)*τ*curvedRayWeight τ v r := by
  have htr : 0 ≤ τ*r := by positivity
  have htr1 : τ*r < 1 := by nlinarith [(lt_div_iff₀ hτ).mp hrt]
  have hpow : r^(-1-v)*r = r^(-v) := by
    calc
      r^(-1-v)*r = r^(-1-v)*r^(1 : ℝ) := by rw [Real.rpow_one]
      _ = r^(-1-v+1) := (Real.rpow_add hr _ _).symm
      _ = _ := by congr 1; ring
  have he : curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ) =
      ((r^(-1-v) : ℝ) : ℂ)*(Complex.exp (Complex.I*((m*Real.arcsin (τ*r) : ℝ) : ℂ)) /
        (Real.sqrt (1-(τ*r)^2) : ℂ)-1) := by unfold curvedRayIntegrand; ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc
    _ ≤ r^(-1-v)*((1+Real.pi*|m|/2)*(τ*r)/Real.sqrt (1-(τ*r)^2)) :=
      mul_le_mul_of_nonneg_left (curved_phase_error m (τ*r) htr htr1)
        (Real.rpow_nonneg hr.le _)
    _ = _ := by
      unfold curvedRayWeight
      calc
        _ = (1+Real.pi*|m|/2)*τ*(r^(-1-v)*r)/Real.sqrt (1-(τ*r)^2) := by ring
        _ = _ := by rw [hpow]; ring

/-- The phase error remains integrable at the singular endpoint, with
a bound uniform in the frequency except for its displayed linear factor. -/
theorem curvedRayIntegrand_error_integral (τ v m s : ℝ)
    (hτ : 0 < τ) (hv : 1 < v) (hs : 0 < s) (hst : s < 1/τ) :
    IntervalIntegrable (fun r => curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ)) volume s (1/τ) ∧
      ‖∫ r in s..(1/τ), curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ)‖ ≤
        (1+Real.pi*|m|/2)*τ*s^(1-v)/min (v-1) 1 := by
  obtain ⟨hiW, hW⟩ := curvedRayWeight_integral_bound τ v s hτ hv hs hst
  have hC : 0 ≤ (1+Real.pi*|m|/2)*τ := by positivity
  have hiB := hiW.const_mul ((1+Real.pi*|m|/2)*τ)
  have hm : Measurable (fun r => curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ)) := by
    unfold curvedRayIntegrand
    fun_prop
  have hbound : ∀ᵐ r : ℝ ∂volume, r ∈ Ioc s (1/τ) →
      ‖curvedRayIntegrand τ v m r-((r^(-1-v) : ℝ) : ℂ)‖ ≤
        (1+Real.pi*|m|/2)*τ*curvedRayWeight τ v r := by
    filter_upwards [volume.ae_ne (1/τ)] with r hr0
    intro hr
    exact curvedRayIntegrand_error_bound τ v m r hτ (hs.trans hr.1)
      (hr.2.lt_of_ne hr0)
  refine ⟨hiB.mono_fun' hm.aestronglyMeasurable ?_, ?_⟩
  · rw [uIoc_of_le hst.le]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr hbound
  · have hh := intervalIntegral.norm_integral_le_of_norm_le hst.le hbound hiB
    rw [intervalIntegral.integral_const_mul] at hh
    exact hh.trans (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hW hC)

end EHP
