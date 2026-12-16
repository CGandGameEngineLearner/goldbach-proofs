module

public import EHP.Deformation.GlobalSourceFlow

@[expose] public section

noncomputable section

open Polynomial Metric Set

namespace EHP

theorem source_trajectories_eq_of_eq_at (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X]) (φ ψ : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hF : ∀ β ∈ U, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ U → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : ∀ β ∈ U, HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β)
    (hψ : ∀ β ∈ U, HasDerivAt ψ ((deformationQuotient (F β)).eval (ψ β)) β)
    (β₀ : ℂ) (hβ₀ : β₀ ∈ U) (heq : φ β₀ = ψ β₀) : EqOn φ ψ U := by
  let a : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have haeq (β : ℂ) (hβ : β ∈ U) : monicFromCoefficients n (a β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2
  have ha (β : ℂ) (hβ : β ∈ U) : HasDerivAt a (targetVectorField n (X ^ 2) (a β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      haeq β hβ, deformationRemainder] using! hder j β hβ
  have hφpair (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => (a t, φ t))
        (coupledTargetVectorField n (X ^ 2) (a β, φ β)) β := by
    simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq β hβ, deformationQuotient]
      using! (ha β hβ).prodMk (hφ β hβ)
  have hψpair (β : ℂ) (hβ : β ∈ U) :
      HasDerivAt (fun t => (a t, ψ t))
        (coupledTargetVectorField n (X ^ 2) (a β, ψ β)) β := by
    simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq β hβ, deformationQuotient]
      using! (ha β hβ).prodMk (hψ β hβ)
  have H := holomorphic_ode_unique_at (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2))
    (fun t => (a t, φ t)) (fun t => (a t, ψ t)) U hU hUc β₀ hβ₀ hφpair hψpair
    (by rw [heq])
  intro β hβ
  exact congrArg Prod.snd (H hβ)

/-- Global trajectories over the closed target disk cannot intersect.
This is set-theoretic injectivity; spatial holomorphy is a further claim. -/
theorem exists_injective_closedDisk_source_flow (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1) :
    ∃ Φ : ℂ → {z : ℂ // ‖(F 0).eval z‖ ≤ 1} → ℂ,
      (∀ z, Φ 0 z = z.val) ∧
      (∀ z β, β ∈ ball (0 : ℂ) 1 →
        HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β) ∧
      (∀ z β, β ∈ ball (0 : ℂ) 1 → (F β).eval (Φ β z) = mobius β ((F 0).eval z)) ∧
      (∀ β ∈ ball (0 : ℂ) 1, Function.Injective (Φ β)) := by
  classical
  choose φ hφ0 hφ hcomp using fun z : {z : ℂ // ‖(F 0).eval z‖ ≤ 1} =>
    global_mobius_source_trajectory n hn F hF hder hcv z z.property
  refine ⟨fun β z => φ z β, hφ0, hφ, hcomp, ?_⟩
  intro β hβ z w heq
  have H := source_trajectories_eq_of_eq_at n hn F (φ z) (φ w) (ball (0 : ℂ) 1)
    isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) hder (hφ z) (hφ w) β hβ heq
  apply Subtype.ext
  simpa only [hφ0] using H (mem_ball_self zero_lt_one)

end EHP
