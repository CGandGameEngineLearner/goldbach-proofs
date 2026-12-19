module

public import EHP.Deformation.BoundaryPolynomial

@[expose] public section

noncomputable section

open Polynomial Metric Set Filter
open scoped Topology

namespace EHP

/-- The boundary polynomial is a genuine coefficient limit from inside
the unit disk. It is independent of arbitrary outside-domain values
of the family chosen by the ODE existence theorem. -/
theorem exists_mobius_boundary_polynomial (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
        (𝓝 (Polynomial.toFn n p)) := by
  obtain ⟨W, a, hW, hξW, heq, han, _⟩ :=
    mobius_polynomial_coefficients_extend n hn F hF hder hcv ξ hξ hpole
  have hevent : (fun β => Polynomial.toFn n (F β)) =ᶠ[𝓝[ball (0 : ℂ) 1] ξ] a := by
    filter_upwards [show W ∈ 𝓝[ball (0 : ℂ) 1] ξ from nhdsWithin_le_nhds (hW.mem_nhds hξW),
      self_mem_nhdsWithin] with β hβW hβ
    exact (heq ⟨hβ, hβW⟩).symm
  have hlim : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (a ξ)) :=
    ((han ξ hξW).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hevent.symm
  have : NeBot (𝓝[ball (0 : ℂ) 1] ξ) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp only [mem_closedBall, dist_zero_right, hξ, le_refl])
  have htop : a ξ ⟨n - 1, by omega⟩ = 0 := by
    apply tendsto_nhds_unique ((continuous_apply ⟨n - 1, by omega⟩).tendsto (a ξ) |>.comp hlim)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with β hβ
    change 0 = (F β).coeff (n - 1)
    have H := (hF β hβ).2.2
    simpa only [IsCentered, (hF β hβ).2.1] using H.symm
  refine ⟨monicFromCoefficients n (a ξ), monicFromCoefficients_monic n _,
    monicFromCoefficients_natDegree n _, (monicFromCoefficients_centered n (by omega) _).mpr htop, ?_⟩
  simpa only [toFn_monicFromCoefficients] using hlim

end EHP
