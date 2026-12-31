import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Congruence
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.ReductionKrull

namespace GD

theorem normalWitness {D : Type} [Group D] (G : Subgroup D) [G.Normal]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (e : G ≃* Gal(Ω/K)) (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) (ρ : D →* Matrix (Fin n) (Fin n) E)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Ω, ∀ g : G,
      (∀ z ∈ S, e g z = z) → ∀ a b, ‖(ρ g.val - 1) a b‖ < ε)
    (g : G) (hg : ρ g.val ≠ 1) :
    ∃ (z : Ω) (S : Finset Ω), e g z ≠ z ∧ ∀ h : G, (∀ x ∈ S, e h x = x) →
      ∀ w : G, (∃ d : D, d⁻¹ * h.val * d = w.val) → e w z = z := by
  letI : TopologicalSpace G := TopologicalSpace.induced e inferInstance
  haveI : IsTopologicalGroup G := isTopologicalGroup_induced e
  have hind : Topology.IsInducing e := ⟨rfl⟩
  have he : Continuous e.symm := hind.continuous_iff.mpr (by
    simp only [Function.comp_def, MulEquiv.apply_symm_apply]
    exact continuous_id)
  haveI : CompactSpace G := Function.Surjective.compactSpace he e.symm.surjective
  let R := (ρ.comp G.subtype).comp e.symm.toMonoidHom
  have hR : Continuous R := by
    apply krullMatrix
    intro ε hε
    obtain ⟨S, hS⟩ := hc ε hε
    exact ⟨S, fun σ hσ => hS (e.symm σ) (by simpa using hσ)⟩
  have hρ : Continuous (fun x : G => ρ x.val) := by
    simpa only [R, Function.comp_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, Subgroup.coe_subtype] using hR.comp hind.continuous
  obtain ⟨N, hN, -, hop, hgN⟩ := congruence G ℓ E n ρ hρ g hg
  let H := (N.comap G.subtype).comap e.symm.toMonoidHom
  have hm (w : G) : e w ∈ H ↔ w.val ∈ N := by
    change (e.symm (e w)).val ∈ N ↔ _
    rw [MulEquiv.symm_apply_apply]
  obtain ⟨z, S, hz, hfix, hS⟩ := krullSep H (hop.preimage he) (e g)
    (fun h => hgN ((hm g).mp h))
  refine ⟨z, S, hz, fun h hσ w hw => hfix _ ((hm w).mpr ?_)⟩
  obtain ⟨d, hd⟩ := hw
  rw [← hd]
  exact hN.conj_mem' h.val ((hm h).mp (hS _ hσ)) d

end GD
