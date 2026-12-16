module

public import EHP.Deformation.BoundaryContinuation
public import EHP.Deformation.Construction

@[expose] public section

noncomputable section

open Polynomial Metric Set Filter
open scoped Topology BigOperators

namespace EHP

theorem finite_mobius_values_locally_bounded (S : Finset ℂ) (v : ℂ → ℂ) (ξ : ℂ)
    (hpole : ∀ ζ ∈ S, 1 - ξ * v ζ ≠ 0) :
    ∃ M : ℝ, ∀ᶠ β in 𝓝 ξ, ∀ ζ ∈ S, ‖mobius β (v ζ)‖ ≤ M := by
  let M : ℝ := ∑ ζ ∈ S, (‖mobius ξ (v ζ)‖ + 1)
  refine ⟨M, (eventually_all_finset S).mpr ?_⟩
  intro ζ hζ
  have hc := (mobius_parameter_hasDerivAt (hpole ζ hζ)).continuousAt.norm
  have H := hc.eventually_lt_const (by linarith : ‖mobius ξ (v ζ)‖ < ‖mobius ξ (v ζ)‖ + 1)
  filter_upwards [H] with β hβ
  exact hβ.le.trans (Finset.single_le_sum (f := fun η => ‖mobius ξ (v η)‖ + 1)
    (fun η _ => by positivity) hζ)

/-- At a unit parameter which is not a pole of any initial critical
value, all coefficient functions have a holomorphic extension. -/
theorem mobius_polynomial_coefficients_extend (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ W : Set ℂ, ∃ a : ℂ → Fin n → ℂ, IsOpen W ∧ ξ ∈ W ∧
      EqOn a (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) 1 ∩ W) ∧
      AnalyticOnNhd ℂ a W ∧
      ∀ β ∈ W, HasDerivAt a (targetVectorField n (X ^ 2) (a β)) β := by
  classical
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
  let S := (F 0).derivative.roots.toFinset
  have hroot (ζ : ℂ) : ζ ∈ S ↔ IsCriticalPoint (F 0) ζ := by
    simp only [S, Multiset.mem_toFinset, mem_roots hne, IsRoot, IsCriticalPoint]
  obtain ⟨M, hM⟩ := finite_mobius_values_locally_bounded S (F 0).eval ξ
    (fun ζ hζ => hpole ζ ((hroot ζ).mp hζ))
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.mp hM
  obtain ⟨B, hB⟩ := exists_norm_bound_of_critical_values n hn M
  let a₀ : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have hrecon (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) : monicFromCoefficients n (a₀ β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
  have hode (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) :
      HasDerivAt a₀ (targetVectorField n (X ^ 2) (a₀ β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      hrecon β hβ, deformationRemainder] using! hder j β hβ
  have hbound (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1 ∩ ball ξ ε) : ‖a₀ β‖ ≤ B := by
    apply hB
    change IsCentered (monicFromCoefficients n (a₀ β)) ∧ _
    rw [hrecon β hβ.1]
    refine ⟨(hF β hβ.1).2.2, ?_⟩
    intro ζ hζ
    obtain ⟨η, hη, heq⟩ := critical_value_of_mobius_flow n hn F (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
      (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
      (fun t ht η hη => mobius_denominator_ne_zero (by simpa using ht)
        (hcv η ((mem_roots hne).mp hη))) β hβ.1 ζ hζ
    rw [heq]
    exact hεM hβ.2 η ((hroot η).mpr hη)
  have hclosure : ξ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp only [mem_closedBall, dist_zero_right, hξ, le_refl]
  obtain ⟨W, a, hW, hξW, heq, ha⟩ := holomorphic_ode_extends_at_boundary
    (targetVectorField n (X ^ 2)) (analytic_targetVectorField n (by omega) (X ^ 2))
    a₀ (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1) ξ hclosure hode ε B hε hbound
  refine ⟨W, a, hW, hξW, heq, ?_, ha⟩
  exact (show DifferentiableOn ℂ a W from
    fun β hβ => (ha β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hW

end EHP
