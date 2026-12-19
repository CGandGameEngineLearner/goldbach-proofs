module

public import EHP.AnalyticTaylorSeries
public import EHP.MobiusPairFirstCoefficient

@[expose] public section
noncomputable section

open Complex Filter Finset Metric Set MeasureTheory
open scoped ENNReal Topology BigOperators

namespace EHP

def mobiusChordFactor (a : ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  (1-z*a)^((-x/2 : ℝ) : ℂ)

/-- The squared modulus of this analytic function gives the magnification kernel. -/
def mobiusPairAnalytic (a b : ℂ) (x : ℝ) : ℂ → ℂ :=
  mobiusChordFactor a x * mobiusChordFactor b x

private theorem chord_mem_slit (a z : ℂ) (ha : ‖a‖=1) (hz : z∈ball (0:ℂ) 1) :
    1-z*a ∈ slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := Complex.re_le_norm (z*a)
  rw [norm_mul,ha,mul_one] at h
  simp only [sub_re,one_re]
  linarith only [mem_ball_zero_iff.mp hz,h]

private theorem mobiusChordFactor_analytic (a : ℂ) (ha : ‖a‖=1) (x : ℝ) :
    AnalyticOnNhd ℂ (mobiusChordFactor a x) (ball (0:ℂ) 1) :=
  AnalyticOnNhd.cpow (analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const))
    analyticOnNhd_const (fun z hz => chord_mem_slit a z ha hz)

theorem mobiusPairAnalytic_analytic (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (x : ℝ) :
    AnalyticOnNhd ℂ (mobiusPairAnalytic a b x) (ball (0:ℂ) 1) :=
  (mobiusChordFactor_analytic a ha x).mul (mobiusChordFactor_analytic b hb x)

theorem mobiusPairAnalytic_norm_sq (a b : ℂ) (x : ℝ) (z : ℂ) :
    ‖mobiusPairAnalytic a b x z‖^2 = mobiusPairKernel a b x z := by
  simp only [mobiusPairAnalytic,Pi.mul_apply,mobiusChordFactor,mobiusPairKernel,norm_mul,
    Complex.norm_cpow_real]
  rw [←Real.mul_rpow (norm_nonneg _) (norm_nonneg _),←Real.rpow_natCast _ 2,
    ←Real.rpow_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  congr 1
  ring

private theorem mobiusChordFactor_deriv (a z : ℂ) (ha : ‖a‖=1) (hz : z∈ball (0:ℂ) 1) (x : ℝ) :
    HasDerivAt (mobiusChordFactor a x) (((x:ℂ)/2)*a*mobiusChordFactor a x z/(1-z*a)) z := by
  have hb := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).mul_const a)
  have hs := chord_mem_slit a z ha hz
  have hd := hb.cpow_const (c:=((-x/2:ℝ):ℂ)) hs
  have hn := Complex.slitPlane_ne_zero hs
  change HasDerivAt (mobiusChordFactor a x)
    (((-x/2:ℝ):ℂ)*(1-z*a)^(((-x/2:ℝ):ℂ)-1)*(0-1*a)) z at hd
  rw [Complex.cpow_sub _ _ hn,Complex.cpow_one] at hd
  convert hd using 1
  dsimp only [mobiusChordFactor]
  push_cast
  ring

private theorem pair_euler_equation (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (x : ℝ) :
    let f := mobiusPairAnalytic a b x
    let D := fun z => z*deriv f z
    D =ᶠ[𝓝 (0:ℂ)] (fun z => z*((a+b)*(D z+((x:ℂ)/2)*f z)) -
      z^2*((a*b)*(D z+(x:ℂ)*f z))) := by
  dsimp only
  filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
  have hd := ((mobiusChordFactor_deriv a z ha hz x).mul (mobiusChordFactor_deriv b z hb hz x)).deriv
  change deriv (mobiusPairAnalytic a b x) z = _ at hd
  rw [hd]
  simp only [mobiusPairAnalytic,Pi.mul_apply]
  field_simp [Complex.slitPlane_ne_zero (chord_mem_slit a z ha hz),
    Complex.slitPlane_ne_zero (chord_mem_slit b z hb hz)]
  ring

/-- The three-term recurrence retains the direction of a chord at every order. -/
theorem mobiusPairAnalytic_coeff_recurrence (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (k : ℕ) :
    let G := analyticTaylorSeries (mobiusPairAnalytic a b x)
    ((k:ℂ)+2)*PowerSeries.coeff (k+2) G =
      (a+b)*((k:ℂ)+1+(x:ℂ)/2)*PowerSeries.coeff (k+1) G -
      (a*b)*((k:ℂ)+x)*PowerSeries.coeff k G := by
  let f := mobiusPairAnalytic a b x
  let D := fun z => z*deriv f z
  let B (t : ℂ) := fun z => D z+t*f z
  have hf : AnalyticAt ℂ f 0 := mobiusPairAnalytic_analytic a b ha hb x _ (mem_ball_self zero_lt_one)
  have hD : AnalyticAt ℂ D 0 := analyticAt_id.mul hf.deriv
  have hB (t : ℂ) : AnalyticAt ℂ (B t) 0 := hD.add (analyticAt_const.mul hf)
  have hcoeff (t : ℂ) (i : ℕ) :
      PowerSeries.coeff i (analyticTaylorSeries (B t)) =
        ((i:ℂ)+t)*PowerSeries.coeff i (analyticTaylorSeries f) := by
    rw [show B t = (fun z => D z+t*f z) from rfl,
      analyticTaylorSeries_add D (fun z => t*f z) hD (analyticAt_const.mul hf),
      analyticTaylorSeries_mul (fun _ => t) f analyticAt_const hf,
      analyticTaylorSeries_const,map_add,PowerSeries.coeff_C_mul,
      show D = (fun z => z*deriv f z) from rfl,analyticTaylorSeries_id_mul_deriv f hf]
    ring
  have hser := analyticTaylorSeries_congr _ _ (pair_euler_equation a b ha hb x)
  change analyticTaylorSeries D =
    analyticTaylorSeries (fun z => z*((a+b)*B ((x:ℂ)/2) z) - z^2*((a*b)*B (x:ℂ) z)) at hser
  rw [analyticTaylorSeries_sub (fun z => z*((a+b)*B ((x:ℂ)/2) z))
        (fun z => z^2*((a*b)*B (x:ℂ) z))
        (analyticAt_id.mul (analyticAt_const.mul (hB _)))
        ((analyticAt_id.pow 2).mul (analyticAt_const.mul (hB _))),
      analyticTaylorSeries_mul (fun z:ℂ => z) (fun z => (a+b)*B ((x:ℂ)/2) z) analyticAt_id (analyticAt_const.mul (hB _)),
      analyticTaylorSeries_mul (fun z:ℂ => z^2) (fun z => (a*b)*B (x:ℂ) z) (analyticAt_id.pow 2) (analyticAt_const.mul (hB _)),
      analyticTaylorSeries_mul (fun _ => a+b) _ analyticAt_const (hB _),
      analyticTaylorSeries_mul (fun _ => a*b) _ analyticAt_const (hB _),
      analyticTaylorSeries_pow (fun z:ℂ => z) analyticAt_id,analyticTaylorSeries_id,
      analyticTaylorSeries_const,analyticTaylorSeries_const] at hser
  have hh := congrArg (PowerSeries.coeff (k+2)) hser
  rw [map_sub,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,hcoeff,hcoeff,
    show D = (fun z => z*deriv f z) from rfl,analyticTaylorSeries_id_mul_deriv f hf] at hh
  push_cast at hh
  dsimp only
  change _*PowerSeries.coeff (k+2) (analyticTaylorSeries f) = _
  linear_combination hh

theorem mobiusPairAnalytic_initial (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) (x : ℝ) :
    let G := analyticTaylorSeries (mobiusPairAnalytic a b x)
    PowerSeries.coeff 0 G=1 ∧ PowerSeries.coeff 1 G=((x:ℂ)/2)*(a+b) := by
  have h := ((mobiusChordFactor_deriv a 0 ha (mem_ball_self zero_lt_one) x).mul
    (mobiusChordFactor_deriv b 0 hb (mem_ball_self zero_lt_one) x)).deriv
  change deriv (mobiusPairAnalytic a b x) 0 = _ at h
  simp [mobiusChordFactor] at h
  constructor
  · simp [mobiusPairAnalytic,mobiusChordFactor]
  · simp only [analyticTaylorSeries_coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one,h]
    ring

end EHP
