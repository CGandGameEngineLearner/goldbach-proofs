module

public import EHP.AnalyticSeriesBound
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

noncomputable section

open Complex Metric Filter Set
open scoped Topology BigOperators

namespace EHP

theorem analytic_norm_sub_bound_closed_disk (f : ℂ → ℂ) (r A : ℝ)
    (hr : 0 < r) (_hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) r))
    (hb : ∀ w ∈ sphere (0 : ℂ) r, ‖f w‖ ≤ A) (z : ℂ) (hz : ‖z‖ < r) :
    ‖f z - f 0‖ ≤ A * ‖z‖ / (r-‖z‖) := by
  let a : ℕ → ℂ := fun j => iteratedDeriv j f 0 / (j.factorial : ℂ)
  have hd : DiffContOnCl ℂ f (ball (0 : ℂ) r) := by
    apply DifferentiableOn.diffContOnCl
    simpa only [closure_ball (0 : ℂ) hr.ne'] using hf.differentiableOn
  have hc (j : ℕ) : ‖a j‖ ≤ A / r^j := by
    have hj := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hd hb
    have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    dsimp only [a]
    rw [norm_div, Complex.norm_natCast]
    calc
      _ ≤ ((j.factorial : ℝ) * A / r^j) / (j.factorial : ℝ) :=
        div_le_div_of_nonneg_right hj hfac.le
      _ = _ := by field_simp
  let q : ℝ := ‖z‖ / r
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) hr.le
  have hq1 : q < 1 := (div_lt_one hr).mpr hz
  have hs := analytic_taylor_hasSum_on_disk f r hr hf z hz
  have ht : HasSum (fun k => z^(k+1) * a (k+1)) (f z - f 0) := by
    simpa only [Finset.sum_range_one, pow_zero, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul] using (hasSum_nat_add_iff' 1).mpr hs
  have hmajor : HasSum (fun k : ℕ => A * q^(k+1)) (A*q*(1-q)⁻¹) := by
    simpa only [pow_succ', mul_assoc] using
      (hasSum_geometric_of_lt_one hq0 hq1).mul_left (A*q)
  have hterm (k : ℕ) : ‖z^(k+1) * a (k+1)‖ ≤ A*q^(k+1) := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖z‖^(k+1) * (A/r^(k+1)) :=
        mul_le_mul_of_nonneg_left (hc (k+1)) (by positivity)
      _ = _ := by dsimp only [q]; rw [div_pow]; ring
  have hnorm : Summable (fun k => ‖z^(k+1) * a (k+1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmajor.summable
  calc
    ‖f z-f 0‖ = ‖∑' k, z^(k+1) * a (k+1)‖ := congrArg norm ht.tsum_eq.symm
    _ ≤ ∑' k, ‖z^(k+1) * a (k+1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' k, A*q^(k+1) := hnorm.tsum_le_tsum hterm hmajor.summable
    _ = A*q*(1-q)⁻¹ := hmajor.tsum_eq
    _ = _ := by dsimp only [q]; field_simp

/-- Only the numerical upper bound is taken to the boundary of the
parameter disk. Analytic continuation to that boundary is unnecessary. -/
theorem analytic_norm_sub_bound_open_disk (f : ℂ → ℂ) (R A : ℝ)
    (hR : 0 < R) (hA : 0 ≤ A)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) R))
    (hb : ∀ w ∈ ball (0 : ℂ) R, ‖f w‖ ≤ A) (z : ℂ) (hz : ‖z‖ < R) :
    ‖f z-f 0‖ ≤ A*‖z‖/(R-‖z‖) := by
  have hc : ContinuousAt (fun r : ℝ => A*‖z‖/(r-‖z‖)) R :=
    continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_pos.mpr hz).ne'
  apply ge_of_tendsto (hc.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] R ≤ 𝓝 R))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hR).filter_mono nhdsWithin_le_nhds,
    (eventually_gt_nhds hz).filter_mono nhdsWithin_le_nhds] with r hr hr0 hzr
  exact analytic_norm_sub_bound_closed_disk f r A hr0 hA
    (hf.mono (closedBall_subset_ball hr))
    (fun w hw => hb w (closedBall_subset_ball hr (sphere_subset_closedBall hw))) z hzr

end EHP
