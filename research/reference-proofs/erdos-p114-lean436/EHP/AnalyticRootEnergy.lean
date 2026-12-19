module

public import EHP.RootSeriesEnergy
public import EHP.AnalyticSeriesBound

@[expose] public section

noncomputable section

open Complex Metric Set Filter
open scoped Topology BigOperators

namespace EHP

/-- Evaluation at a complete set of root directions retains the
orthogonality between different residue classes of Taylor coefficients. -/
theorem analytic_root_energy_bound (m : ℕ) [NeZero m] (H : ℂ → ℂ)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0) (q E : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hu : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k + 2) H 0 / ((k + 2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k + 2) H 0 /
      ((k + 2).factorial : ℂ)‖ ^ 2) ≤ E) :
    (∑ ν : ZMod m, ‖H ((q : ℂ) * ZMod.stdAddChar ν) - 1‖ ^ 2) ≤
      (m : ℝ) * E * q ^ 4 / (1 - q ^ (2 * m)) := by
  let a : ℕ → ℂ := fun k => iteratedDeriv k H 0 / (k.factorial : ℂ)
  have ha0 : a 0 = 1 := by simp [a, hH0]
  have ha1 : a 1 = 0 := by simp [a, iteratedDeriv_one, hH1]
  let v : ZMod m → ℂ := fun ν =>
    (H ((q : ℂ) * ZMod.stdAddChar ν) - 1) / ZMod.stdAddChar ν ^ 2
  have hv (ν : ZMod m) : HasSum
      (fun k => a (k + 2) * ((q ^ (k + 2) : ℝ) : ℂ) *
        ZMod.stdAddChar ((k : ZMod m) * ν)) (v ν) := by
    have hc : ‖(ZMod.stdAddChar ν : ℂ)‖ = 1 := AddChar.norm_apply _ _
    have hc0 : (ZMod.stdAddChar ν : ℂ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hc
      norm_num at hc
    obtain ⟨r, hqr, hr1⟩ := exists_between hq1
    have hr : 0 < r := lt_of_le_of_lt hq0 hqr
    have hnorm : ‖(q : ℂ) * ZMod.stdAddChar ν‖ = q := by
      rw [norm_mul, hc, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    have hs := analytic_taylor_hasSum_on_disk H r hr
      (hHa.mono (closedBall_subset_ball hr1)) ((q : ℂ) * ZMod.stdAddChar ν)
      (by rwa [hnorm])
    change HasSum (fun k => ((q : ℂ) * ZMod.stdAddChar ν) ^ k * a k)
      (H ((q : ℂ) * ZMod.stdAddChar ν)) at hs
    have ht := (hasSum_nat_add_iff' 2).mpr hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ha0, ha1,
      pow_zero, mul_one, mul_zero, zero_add, add_zero] at ht
    have hd := ht.div_const (ZMod.stdAddChar ν ^ 2)
    convert! hd using 1
    ext k
    have hchar : ZMod.stdAddChar ((k : ZMod m) * ν) =
        (ZMod.stdAddChar ν : ℂ) ^ k := by
      simpa only [nsmul_eq_mul] using AddChar.map_nsmul_eq_pow ZMod.stdAddChar k ν
    simp only [hchar, Complex.ofReal_pow, Complex.ofReal_mul, mul_pow, pow_add]
    field_simp

  have hb := root_series_energy_bound m (fun k => a (k + 2)) v q E
    hq0 hq1 hu hE hv
  have hn (ν : ZMod m) : ‖v ν‖ = ‖H ((q : ℂ) * ZMod.stdAddChar ν) - 1‖ := by
    simp only [v, norm_div, norm_pow, AddChar.norm_apply, one_pow, div_one]
  simpa only [hn] using hb

end EHP
