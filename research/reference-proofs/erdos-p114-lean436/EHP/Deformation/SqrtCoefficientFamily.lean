module

public import EHP.Deformation.SqrtJetEvaluation
public import EHP.Deformation.QuotientCoefficientFamily
public import EHP.Deformation.SquareRoot

@[expose] public section

noncomputable section

open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

theorem square_root_linear_ode (J H A : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hHa : AnalyticOnNhd ℂ H U) (hpow : ∀ t ∈ U, H t ^ 2 = J t)
    (hne : ∀ t ∈ U, H t ≠ 0)
    (hJ : ∀ t ∈ U, HasDerivAt J (A t * J t) t) (t : ℂ) (ht : t ∈ U) :
    HasDerivAt H (A t / 2 * H t) t := by
  have hD := (hHa t ht).differentiableAt.hasDerivAt
  have he : (fun u => H u ^ 2) =ᶠ[𝓝 t] J := by
    filter_upwards [hU.mem_nhds ht] with u hu
    exact hpow u hu
  have hid := ((hD.pow 2).congr_of_eventuallyEq he.symm).unique (hJ t ht)
  rw [← hpow t ht] at hid
  simp only [Nat.cast_ofNat] at hid
  have hder : deriv H t = A t / 2 * H t := by
    apply mul_left_cancel₀ (hne t ht)
    linear_combination (1 / 2 : ℂ) * hid
  rwa [hder] at hD

/-- Every Taylor coefficient of the actual source square root is the
polynomial produced by the transport recurrence. -/
theorem source_square_root_coefficient (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1)
    (H : ℂ → ℂ) (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = deriv (Φ β) z) (k : ℕ) :
    iteratedDeriv k H 0 / (k.factorial : ℂ) =
      (sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z := by
  have hn0 : 0 < n := by omega
  have hFa (j : ℕ) : AnalyticOnNhd ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) from
      fun t ht => (hder j t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hQa := deformationQuotient_coeff_analytic n hn0 F _ isOpen_ball hF hFa
  have hQd (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      (deformationQuotient (F t)).natDegree ≤ n + 1 :=
    (deformationQuotient_family_degree n hn0 F _ hF t ht).le
  have hHne (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : H t ≠ 0 := by
    intro he
    have hJne := source_family_derivative_ne_zero n hn F R hR Φ
      hF hder hΦ0 hΦ hcomp han t z ht hz
    rw [← hpow t ht, he, zero_pow (by norm_num : 2 ≠ 0)] at hJne
    exact hJne rfl
  have hHd := square_root_linear_ode (fun t => deriv (Φ t) z) H
    (fun t => (deformationQuotient (F t)).derivative.eval (Φ t z)) _
    isOpen_ball hHa hpow hHne
    (fun t ht => source_jacobian_hasDerivAt n hn F R Φ hF hder hΦ hcomp han t z ht hz)
  exact sourceSqrtCoefficient_eval n (fun β => deformationQuotient (F β)) _ isOpen_ball
    (mem_ball_self hR) hQd hQa (fun t => Φ t z) H z (hΦ0 z hz) hH0
    (hΦ z hz) hHd k

end EHP
