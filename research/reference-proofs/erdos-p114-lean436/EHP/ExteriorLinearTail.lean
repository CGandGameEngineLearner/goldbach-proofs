module

public import EHP.LinearTailSeries
public import EHP.RootAverageSeries
public import EHP.AnalyticCauchyGrowth

@[expose] public section

noncomputable section

open Complex Metric Set Filter
open scoped Topology BigOperators

namespace EHP

/-- The linear contribution from the two real rays, expressed in the
coefficients of the normalized exterior square root. -/
def exteriorLinearTail (m : ℕ) (H : ℂ → ℂ) (c x R : ℝ) : ℂ :=
  (R ^ x : ℝ) * ∑' k : ℕ,
    (linearTailWeight ((c / R)^2) x k : ℂ) *
      (iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ))

theorem exteriorLinearTail_bound (m : ℕ) (hm : 2 ≤ m) (H : ℂ → ℂ)
    (c x R E : ℝ) (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (hs : Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) H 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : (∑' k : ℕ, ‖iteratedDeriv (k+2) H 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    ‖exteriorLinearTail m H c x R‖ ≤
      Real.sqrt E * R^x * (c/R)^2 / ((2-x)*Real.sqrt (1-(c/R)^4)) := by
  have hR : 0 < R := hc.trans hRc
  have hq0 : 0 ≤ c/R := (div_pos hc hR).le
  have hq1 : c/R < 1 := (div_lt_one hR).mpr hRc
  have hq2 : (c/R)^2 < 1 := pow_lt_one₀ hq0 hq1 (by norm_num)
  obtain ⟨hu, hsub⟩ := positive_multiple_coefficient_energy m hm
    (fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)) hs
  have hb := (linear_tail_series_bound
    (fun k => iteratedDeriv (m*(k+1)) H 0 / ((m*(k+1)).factorial : ℂ))
    ((c/R)^2) x E (sq_nonneg _) hq2 hx hu (hsub.trans hE)).2
  unfold exteriorLinearTail
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hR x)]
  calc
    _ ≤ R^x * (Real.sqrt E * (c/R)^2 / ((2-x)*Real.sqrt (1-((c/R)^2)^2))) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hR.le x)
    _ = _ := by rw [← pow_mul]; norm_num only [Nat.reduceMul]; ring

theorem exteriorLinearTail_analytic (m : ℕ) (hm : 2 ≤ m)
    (H : ℂ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (c x R E : ℝ) (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (ha : ∀ j, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U)
    (hs : ∀ β ∈ U, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : ∀ β ∈ U, (∑' k : ℕ, ‖iteratedDeriv (k+2) (H β) 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) :
    AnalyticOnNhd ℂ (fun β => exteriorLinearTail m (H β) c x R) U := by
  have hR : 0 < R := hc.trans hRc
  have hq0 : 0 ≤ c/R := (div_pos hc hR).le
  have hq1 : c/R < 1 := (div_lt_one hR).mpr hRc
  have hq2 : (c/R)^2 < 1 := pow_lt_one₀ hq0 hq1 (by norm_num)
  apply analyticOnNhd_const.mul
  apply linear_tail_series_analytic _ U hU ((c/R)^2) x (Real.sqrt E)
    (sq_nonneg _) hq2 hx (fun k => ha (m*(k+1)))
  intro k β hβ
  obtain ⟨hu, hsub⟩ := positive_multiple_coefficient_energy m hm
    (fun j => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) (hs β hβ)
  have hE0 : 0 ≤ E := (tsum_nonneg (fun k => sq_nonneg _)).trans (hE β hβ)
  exact (Real.le_sqrt (norm_nonneg _) hE0).mpr
    (((hu.le_tsum k (fun j _ => sq_nonneg _)).trans hsub).trans (hE β hβ))

/-- The variation is controlled on an open parameter disk. No values or
analytic continuation on its boundary are assumed. -/
theorem exteriorLinearTail_variation (m : ℕ) (hm : 2 ≤ m)
    (H : ℂ → ℂ → ℂ) (b c x R E : ℝ) (hb : 0 < b)
    (hc : 0 < c) (hRc : c < R) (hx : x < 2)
    (ha : ∀ j, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) (ball (0 : ℂ) b))
    (hs : ∀ β ∈ ball (0 : ℂ) b, Summable (fun k : ℕ =>
      ‖iteratedDeriv (k+2) (H β) 0 / ((k+2).factorial : ℂ)‖ ^ 2))
    (hE : ∀ β ∈ ball (0 : ℂ) b, (∑' k : ℕ, ‖iteratedDeriv (k+2) (H β) 0 /
      ((k+2).factorial : ℂ)‖ ^ 2) ≤ E) (β : ℂ) (hβ : ‖β‖ < b) :
    ‖exteriorLinearTail m (H β) c x R - exteriorLinearTail m (H 0) c x R‖ ≤
      (Real.sqrt E * R^x * (c/R)^2 / ((2-x)*Real.sqrt (1-(c/R)^4))) *
        ‖β‖ / (b-‖β‖) := by
  refine analytic_norm_sub_bound_open_disk
    (fun w => exteriorLinearTail m (H w) c x R) b _ hb ?_ ?_ ?_ β hβ
  · have hR : 0 < R := hc.trans hRc
    have hx0 : 0 < 2-x := by linarith
    positivity
  · exact exteriorLinearTail_analytic m hm H _ isOpen_ball c x R E hc hRc hx ha hs hE
  · intro w hw
    exact exteriorLinearTail_bound m hm (H w) c x R E hc hRc hx (hs w hw) (hE w hw)

end EHP
