module

public import EHP.Deformation.BoundaryValue

@[expose] public section

noncomputable section

open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/-- The critical resultant identity persists at a pole-free boundary
parameter. The boundary polynomial is specified by its coefficient
limit, not by evaluating an arbitrarily extended total family. -/
theorem boundary_critical_resultant (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hlim : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (Polynomial.toFn n p))) (w : ℂ) :
    criticalResultant n p w =
      ((F 0).derivative.roots.map (fun ζ => mobius ξ ((F 0).eval ζ) - w)).prod := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
  have hnb : NeBot (𝓝[ball (0 : ℂ) 1] ξ) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp only [mem_closedBall, dist_zero_right, hξ, le_refl])
  have hrecon := monicFromCoefficients_toFn_of_degree p n hp hd
  have hl₀ := ((analytic_criticalResultant n w) (Polynomial.toFn n p)
    (mem_univ _)).continuousAt.tendsto.comp hlim
  simp only [hrecon] at hl₀
  have hl : Tendsto (fun β => criticalResultant n (F β) w)
      (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (criticalResultant n p w)) := by
    apply hl₀.congr'
    filter_upwards [self_mem_nhdsWithin] with β hβ
    simp only [Function.comp_apply,
      monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1]
  have hr : Tendsto
      (fun β => ((F 0).derivative.roots.map (fun ζ => mobius β ((F 0).eval ζ) - w)).prod)
      (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (((F 0).derivative.roots.map (fun ζ => mobius ξ ((F 0).eval ζ) - w)).prod)) := by
    apply tendsto_multiset_prod
    intro ζ hζ
    exact ((mobius_parameter_hasDerivAt (hpole ζ ((mem_roots hne).mp hζ))).continuousAt.sub
      continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact mobius_flow_critical_resultant n hn F (ball (0 : ℂ) 1) isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
    (fun t ht ζ hζ => mobius_denominator_ne_zero (by simpa using ht)
      (hcv ζ ((mem_roots hne).mp hζ))) w β hβ

theorem mobius_unit_value_on_limiting_line (ξ v : ℂ) (hξ : ‖ξ‖ = 1)
    (hv : ‖v‖ = 1) (hpole : 1 - ξ * v ≠ 0) :
    (ξ * mobius ξ v).re = -(1 / 2 : ℝ) := by
  have hcancel : mobius ξ v * (1 - ξ * v) = v := div_mul_cancel₀ v hpole
  have he : mobius ξ v = v * (1 + ξ * mobius ξ v) := by
    linear_combination hcancel
  have hnorm : ‖mobius ξ v‖ = ‖1 + ξ * mobius ξ v‖ := by
    calc
      ‖mobius ξ v‖ = ‖v * (1 + ξ * mobius ξ v)‖ := congrArg norm he
      _ = ‖1 + ξ * mobius ξ v‖ := by rw [norm_mul, hv, one_mul]
  have H := (norm_eq_norm_one_add_iff ξ (mobius ξ v)).mp hnorm
  rw [hξ] at H
  nlinarith

/-- All critical values of the limiting polynomial lie on the limiting
affine line when the original critical values lie on the unit circle. -/
theorem exists_mobius_boundary_polynomial_on_line (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
        (𝓝 (Polynomial.toFn n p)) ∧
      ∀ ζ, IsCriticalPoint p ζ → (ξ * p.eval ζ).re = -(1 / 2 : ℝ) := by
  obtain ⟨p, hp, hd, hc, hlim⟩ := exists_mobius_boundary_polynomial n hn F hF hder
    (fun ζ hζ => (hcv ζ hζ).le) ξ hξ hpole
  refine ⟨p, hp, hd, hc, hlim, ?_⟩
  intro ζ hζ
  have H := boundary_critical_resultant n hn F hF hder (fun η hη => (hcv η hη).le)
    ξ hξ hpole p hp hd hlim (p.eval ζ)
  rw [criticalResultant_eq_zero_of_critical n hn p hp hd ζ hζ] at H
  obtain ⟨η, hη, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hη' : IsCriticalPoint (F 0) η := (mem_roots (derivative_ne_zero.mpr
    (by rw [(hF 0 h0).2.1]; omega))).mp hη
  rw [← sub_eq_zero.mp he]
  exact mobius_unit_value_on_limiting_line ξ ((F 0).eval η) hξ (hcv η hη') (hpole η hη')

end EHP
