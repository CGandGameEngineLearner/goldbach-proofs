module

public import EHP.AnalyticSeriesBound
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

noncomputable section

open Complex Filter Metric Set
open scoped Topology BigOperators

namespace EHP

/-- Uniform bounds on the spatial Taylor coefficients turn coefficient
analyticity into analyticity of the actual function at every interior
spatial point. -/
theorem analytic_family_value_of_coefficient_bound
    (H : ℂ → ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (B : ℝ)
    (hHa : ∀ β ∈ U, AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1))
    (hcoef : ∀ j : ℕ, AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U)
    (hbound : ∀ β ∈ U, ∀ j : ℕ, ‖iteratedDeriv j (H β) 0 / (j.factorial : ℂ)‖ ≤ B)
    (t : ℂ) (ht : ‖t‖ < 1) : AnalyticOnNhd ℂ (fun β => H β t) U := by
  let a : ℕ → ℂ → ℂ := fun j β => t ^ j * (iteratedDeriv j (H β) 0 / (j.factorial : ℂ))
  have hs : Summable (fun j : ℕ => ‖t‖ ^ j * B) :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_right B
  have hd : ∀ j, DifferentiableOn ℂ (a j) U := by
    intro j
    exact (analyticOnNhd_const.mul (hcoef j)).differentiableOn
  have hb : ∀ j β, β ∈ U → ‖a j β‖ ≤ ‖t‖ ^ j * B := by
    intro j β hβ
    dsimp only [a]
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hbound β hβ j) (pow_nonneg (norm_nonneg t) j)
  have hsum := differentiableOn_tsum_of_summable_norm hs hd hU hb
  have he : EqOn (fun β => ∑' j, a j β) (fun β => H β t) U := by
    intro β hβ
    obtain ⟨r, htr, hr1⟩ := exists_between ht
    have hr : 0 < r := (norm_nonneg t).trans_lt htr
    have ha : AnalyticOnNhd ℂ (H β) (closedBall (0 : ℂ) r) :=
      (hHa β hβ).mono (closedBall_subset_ball hr1)
    exact (analytic_taylor_hasSum_on_disk (H β) r hr ha t htr).tsum_eq
  exact (hsum.congr he.symm).analyticOnNhd hU

end EHP
