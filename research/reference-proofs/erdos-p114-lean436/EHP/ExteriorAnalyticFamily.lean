module

public import EHP.ExteriorJacobianParameter
public import EHP.AnalyticCoefficientFamily
public import EHP.ExteriorEnergyBound

@[expose] public section

noncomputable section

open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology BigOperators ENNReal

namespace EHP

/-- This coarse uniform bound is used only for normal convergence;
the sharper square-sum bound is retained in the quantitative estimates. -/
theorem exterior_coefficient_uniform_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) (j : ℕ) :
    ‖iteratedDeriv j H 0 / (j.factorial : ℂ)‖ ≤
      mobiusUniversalBound p.natDegree / (2 * Real.pi) + 1 := by
  let u : ℕ → ℂ := fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)
  have he := exterior_length_parseval p hp (by omega) hcv g hg0 hga hg H hHa hH
  obtain ⟨hs, hsum⟩ := square_coefficients_summable_of_parseval u (length p)
    (length_lt_top p (by omega)).ne he
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (length_le_mobiusUniversalBound p.natDegree hn p hp rfl)
  rw [ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg p.natDegree hn)] at hle
  have htotal : (∑' k : ℕ, ‖u k‖ ^ 2) ≤ mobiusUniversalBound p.natDegree / (2 * Real.pi) := by
    rw [le_div_iff₀ Real.two_pi_pos]
    nlinarith [hsum]
  have hsingle : ‖u j‖ ^ 2 ≤ ∑' k : ℕ, ‖u k‖ ^ 2 :=
    hs.le_tsum j (fun k _ => sq_nonneg ‖u k‖)
  change ‖u j‖ ≤ _
  nlinarith [sq_nonneg (‖u j‖ - 1/2)]

/-- Pointwise exterior inverses and normalized square roots form an
analytic family in the parameter. The conclusion is about their actual
values throughout the disk, rather than just their formal coefficients. -/
theorem exterior_square_root_analytic_in_parameter
    (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X]) (g H : ℂ → ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U)
    (hFa : ∀ j ≤ n, AnalyticOnNhd ℂ (fun β => (F β).coeff j) U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n ∧
      ∀ ζ, IsCriticalPoint (F β) ζ → ‖(F β).eval ζ‖ ≤ 1)
    (hg : ∀ β ∈ U, g β 0 = 1 ∧ AnalyticOnNhd ℂ (g β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval (homogenizedPolynomial (F β)) t (g β t) = 1)
    (hH : ∀ β ∈ U, H β 0 = 1 ∧ AnalyticOnNhd ℂ (H β) (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H β t ^ 2 = exteriorJacobian (g β) t)
    (t : ℂ) (ht : ‖t‖ < 1) : AnalyticOnNhd ℂ (fun β => H β t) U := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hcoef (j : ℕ) : AnalyticOnNhd ℂ
      (fun β => iteratedDeriv j (H β) 0 / (j.factorial : ℂ)) U := by
    intro b hb
    apply exterior_jacobian_coefficient_analyticAt n (by omega) F g H b
      (fun j hj => hFa j hj b hb) _ _ j
    · filter_upwards [hU.mem_nhds hb] with β hβ
      refine ⟨(hF β hβ).1, (hF β hβ).2.1, (hg β hβ).1, (hg β hβ).2.1 0 h0, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds h0] with s hs
      exact (hg β hβ).2.2 s hs
    · filter_upwards [hU.mem_nhds hb] with β hβ
      refine ⟨(hH β hβ).1, ((hH β hβ).2.1 0 h0).continuousAt, ?_⟩
      filter_upwards [isOpen_ball.mem_nhds h0] with s hs
      exact (hH β hβ).2.2 s hs
  apply analytic_family_value_of_coefficient_bound H U hU
    (mobiusUniversalBound n / (2 * Real.pi) + 1)
    (fun β hβ => (hH β hβ).2.1) hcoef _ t ht
  intro β hβ j
  have hb := exterior_coefficient_uniform_bound (F β) (hF β hβ).1
    (by simpa only [(hF β hβ).2.1] using hn) (hF β hβ).2.2
    (g β) (H β) (hg β hβ).1 (hg β hβ).2.1 (hg β hβ).2.2
    (hH β hβ).2.1 (hH β hβ).2.2 j
  simpa only [(hF β hβ).2.1] using hb

end EHP
