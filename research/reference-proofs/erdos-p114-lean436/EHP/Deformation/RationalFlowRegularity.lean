module

public import EHP.Deformation.RationalFlow
public import EHP.Deformation.ODEFamily
public import EHP.Deformation.AutonomousScalarFlow
public import EHP.Deformation.SourceDerivative

@[expose] public section

noncomputable section

open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

theorem rational_graph_norm_sub_le (D : ℂ[X]) (x y : ℂ × ℂ) (B C : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hDx : D.eval x.1 * x.2 = 1) (hDy : D.eval y.1 * y.2 = 1)
    (hLip : ‖D.eval y.1 - D.eval x.1‖ ≤ C * ‖y.1 - x.1‖) :
    ‖x - y‖ ≤ (1 + B ^ 2 * C) * ‖x.1 - y.1‖ := by
  have hx2 := (norm_prod_le_iff.mp hx).2
  have hy2 := (norm_prod_le_iff.mp hy).2
  have hid : x.2 - y.2 = x.2 * y.2 * (D.eval y.1 - D.eval x.1) := by
    calc
      x.2 - y.2 = x.2 * (D.eval y.1 * y.2) - y.2 * (D.eval x.1 * x.2) := by
        rw [hDy, hDx, mul_one, mul_one]
      _ = _ := by ring
  have h2 : ‖x.2 - y.2‖ ≤ B ^ 2 * C * ‖x.1 - y.1‖ := by
    rw [hid, norm_mul, norm_mul]
    calc
      ‖x.2‖ * ‖y.2‖ * ‖D.eval y.1 - D.eval x.1‖ ≤
          B * B * (C * ‖y.1 - x.1‖) := by gcongr
      _ = B ^ 2 * C * ‖x.1 - y.1‖ := by rw [norm_sub_rev y.1 x.1]; ring
  rw [Prod.norm_def]
  apply max_le
  · change ‖x.1 - y.1‖ ≤ _
    nlinarith [norm_nonneg (x.1 - y.1), mul_nonneg (sq_nonneg B) hC]
  · change ‖x.2 - y.2‖ ≤ _
    nlinarith [norm_nonneg (x.1 - y.1)]

/-- A rational vector field admits a uniform holomorphic and univalent local
flow on every open set with bounded lifted initial states. All statements
include zeros of the numerator; these are removed by analyticity. -/
theorem exists_regular_rational_flow (N D : ℂ[X]) (hN : N ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (hD : ∀ z ∈ U, D.eval z ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ z ∈ U, ‖(z, (D.eval z)⁻¹)‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ χ : ℂ → ℂ → ℂ,
      (∀ z ∈ U, χ 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun s => χ s z) (N.eval (χ t z) / D.eval (χ t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (χ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (χ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (χ t) z ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, D.eval (χ t z) ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖χ t z - z‖ ≤ M * ‖t‖) := by
  let α : ℂ → ℂ × ℂ := fun z => (z, (D.eval z)⁻¹)
  let V := rationalLiftVectorField N D
  have hV := analytic_rationalLiftVectorField N D
  obtain ⟨R, hR, M, hM, γ, H⟩ := exists_uniform_holomorphic_ode_family V hV α U B hB hbound
  let χ : ℂ → ℂ → ℂ := fun t z => (γ z t).1
  have h0 : ∀ z ∈ U, γ z 0 = α z := fun z hz => (H z hz).1
  have hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (γ z) (V (γ z t)) t := fun z hz => (H z hz).2.1
  have hγB : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B + 1 :=
    fun z hz => (H z hz).2.2.1
  have hi (z : ℂ) (hz : z ∈ U) : D.eval (γ z 0).1 * (γ z 0).2 = 1 := by
    rw [h0 z hz]
    exact mul_inv_cancel₀ (hD z hz)
  have heq (z : ℂ) (hz : z ∈ U) := rationalLift_scalar_equation N D (γ z) R hR
    (hflow z hz) (hi z hz)
  have hinv (z : ℂ) (hz : z ∈ U) := rationalLift_invariant N D (γ z) R hR
    (hflow z hz) (hi z hz)
  have hχ0 : ∀ z ∈ U, χ 0 z = z := by
    intro z hz
    simp only [χ, h0 z hz, α]
  have hχflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun s => χ s z) (N.eval (χ t z) / D.eval (χ t z)) t :=
    fun z hz t ht => (heq z hz t ht).2.2
  have hα : ContinuousOn α U := by
    exact continuousOn_id.prodMk (D.continuous.continuousOn.inv₀ hD)
  have hcontinuous (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : ContinuousOn (χ t) U := by
    exact (bounded_ode_family_continuousOn V hV α U hα γ R (B + 1)
      h0 hflow hγB t ht).fst
  have han (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : AnalyticOnNhd ℂ (χ t) U := by
    apply scalar_flow_analyticOnNhd (fun z => N.eval z / D.eval z) χ U hU R hR
      (fun z hz => ((AnalyticOnNhd.eval_polynomial N) z (mem_univ _)).div
        ((AnalyticOnNhd.eval_polynomial D) z (mem_univ _)) (hD z hz))
      hχ0 hχflow _ t ht (hcontinuous t ht)
    apply (finite_setOfPred_isRoot hN).countable.mono
    intro z hz
    exact (div_eq_zero_iff.mp hz.2).resolve_right (hD z hz.1)
  have hαinj : InjOn α U := fun z _ w _ h => congrArg Prod.fst h
  have hinj (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : InjOn (χ t) U := by
    intro z hz w hw hzw
    apply bounded_ode_family_injOn V hV α U hαinj γ R (B + 1) h0 hflow hγB t ht hz hw
    apply Prod.ext
    · exact hzw
    · rw [(heq z hz t ht).2.1, (heq w hw t ht).2.1]
      change (D.eval (χ t z))⁻¹ = (D.eval (χ t w))⁻¹
      rw [hzw]
  have hder (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ U) :
      deriv (χ t) z ≠ 0 := by
    obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV (B + 1)
    obtain ⟨C, hC, hDC⟩ := exists_lipschitz_bound_on_bounded_states D.eval
      (AnalyticOnNhd.eval_polynomial D) (B + 1)
    apply derivative_ne_zero_of_lower_lipschitz (χ t) U hU
      ((1 + (B + 1) ^ 2 * C) * Real.exp (‖t‖ * L)) z (deriv (χ t) z) hz
      (han t ht z hz).differentiableAt.hasDerivAt
    intro w hw
    have Hrev := holomorphic_ode_reverse_stability V (γ w) (γ z) R L
      (hflow w hw) (hflow z hz)
      (fun s hs => hLip _ _ (hγB w hw s hs) (hγB z hz s hs)) t ht
    have Hnorm := rational_graph_norm_sub_le D (γ w t) (γ z t) (B + 1) C
      (by linarith) hC (hγB w hw t ht) (hγB z hz t ht)
      (hinv w hw t ht) (hinv z hz t ht)
      (hDC _ _ (norm_prod_le_iff.mp (hγB z hz t ht)).1
        (norm_prod_le_iff.mp (hγB w hw t ht)).1)
    have Hinit : ‖w - z‖ ≤ ‖γ w 0 - γ z 0‖ := by
      rw [h0 w hw, h0 z hz]
      exact norm_fst_le (α w - α z)
    calc
      ‖w - z‖ ≤ ‖γ w 0 - γ z 0‖ := Hinit
      _ ≤ ‖γ w t - γ z t‖ * Real.exp (‖t‖ * L) := Hrev
      _ ≤ ((1 + (B + 1) ^ 2 * C) * ‖χ t w - χ t z‖) * Real.exp (‖t‖ * L) :=
        mul_le_mul_of_nonneg_right Hnorm (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨R, hR, M, hM, χ, hχ0, hχflow, han, hinj, hder,
    (fun z hz t ht => (heq z hz t ht).1), ?_⟩
  intro z hz t ht
  exact (norm_fst_le (γ z t - α z)).trans ((H z hz).2.2.2 t ht)

end EHP
