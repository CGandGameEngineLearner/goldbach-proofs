module

public import EHP.AnalyticTaylorSeries
public import EHP.BetaHalfSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section
open Complex Filter Metric Set
open scoped Topology
namespace EHP

/-- Its squared modulus on the unit circle is the kernel of an antipodal pair. -/
def antipodalAnalytic (x : ℝ) (z : ℂ) : ℂ := (1-z^2)^((-x/2:ℝ):ℂ)

private theorem antipodal_base_mem_slit (z : ℂ) (hz : z∈ball (0:ℂ) 1) :
    1-z^2 ∈ slitPlane := by
  have h : ‖z‖<1 := mem_ball_zero_iff.mp hz
  have hs := pow_lt_pow_left₀ h (norm_nonneg z) (by decide : (2:ℕ)≠0)
  have hr := Complex.re_le_norm (z^2)
  rw [norm_pow] at hr
  apply Complex.mem_slitPlane_iff.mpr
  left
  simp only [sub_re,one_re]
  linarith only [hs,hr]

theorem antipodalAnalytic_analytic (x : ℝ) :
    AnalyticOnNhd ℂ (antipodalAnalytic x) (ball (0:ℂ) 1) := by
  exact AnalyticOnNhd.cpow (analyticOnNhd_const.sub (analyticOnNhd_id.pow 2))
    analyticOnNhd_const antipodal_base_mem_slit

theorem antipodalAnalytic_even_coefficient (x : ℝ) (j : ℕ) :
    PowerSeries.coeff (2*j) (analyticTaylorSeries (antipodalAnalytic x)) =
      (pochhammerCoefficient (x/2) j : ℂ) := by
  let f := antipodalAnalytic x
  let D : ℂ → ℂ := fun z => z*deriv f z
  have ha : AnalyticAt ℂ f 0 := antipodalAnalytic_analytic x _ (mem_ball_self zero_lt_one)
  have hD : AnalyticAt ℂ D 0 := analyticAt_id.mul ha.deriv
  have he : D =ᶠ[𝓝 (0:ℂ)] (fun z => z^2*(D z+(x:ℂ)*f z)) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    have hb := (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).pow 2)
    have hslit := antipodal_base_mem_slit z hz
    have h' := (hb.cpow_const (c:=((-x/2:ℝ):ℂ)) hslit).deriv
    change deriv f z = _ at h'
    have hn := Complex.slitPlane_ne_zero hslit
    simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,zero_sub] at h'
    change deriv f z = ((-x/2:ℝ):ℂ)*(1-z^2)^(((-x/2:ℝ):ℂ)-1)*(-(2*z)) at h'
    rw [Complex.cpow_sub _ _ hn,Complex.cpow_one] at h'
    dsimp only [D]
    rw [h']
    change _ = _^2*(_+(x:ℂ)*(1-z^2)^((-x/2:ℝ):ℂ))
    push_cast
    field_simp [hn]
    ring
  let G := analyticTaylorSeries f
  have hrec (k : ℕ) : (k+2:ℂ)*PowerSeries.coeff (k+2) G =
      ((k:ℂ)+x)*PowerSeries.coeff k G := by
    have hser := analyticTaylorSeries_congr _ _ he
    rw [analyticTaylorSeries_mul (fun z:ℂ => z^2) (fun z => D z+(x:ℂ)*f z)
          (analyticAt_id.pow 2) (hD.add (analyticAt_const.mul ha)),
        analyticTaylorSeries_pow (fun z:ℂ => z) analyticAt_id,analyticTaylorSeries_id,
        analyticTaylorSeries_add D (fun z => (x:ℂ)*f z) hD (analyticAt_const.mul ha),
        analyticTaylorSeries_mul (fun _ => (x:ℂ)) f analyticAt_const ha,analyticTaylorSeries_const] at hser
    have hh := congrArg (PowerSeries.coeff (k+2)) hser
    rw [PowerSeries.coeff_X_pow_mul,map_add,PowerSeries.coeff_C_mul] at hh
    change PowerSeries.coeff (k+2) (analyticTaylorSeries (fun z => z*deriv f z)) =
      PowerSeries.coeff k (analyticTaylorSeries (fun z => z*deriv f z))+
        (x:ℂ)*PowerSeries.coeff k G at hh
    rw [analyticTaylorSeries_id_mul_deriv f ha,analyticTaylorSeries_id_mul_deriv f ha] at hh
    push_cast at hh
    change _*PowerSeries.coeff (k+2) (analyticTaylorSeries f) =
      _*PowerSeries.coeff k (analyticTaylorSeries f)
    linear_combination hh
  change PowerSeries.coeff (2*j) G = _
  induction j with
  | zero => simp [G,f,antipodalAnalytic,pochhammerCoefficient]
  | succ j ih =>
    rw [Nat.mul_succ,pochhammerCoefficient_succ]
    push_cast
    apply (eq_div_iff (by exact_mod_cast (Nat.succ_ne_zero j) : (j:ℂ)+1≠0)).mpr
    have h := hrec (2*j)
    rw [ih] at h
    push_cast at h
    linear_combination h/2

end EHP
