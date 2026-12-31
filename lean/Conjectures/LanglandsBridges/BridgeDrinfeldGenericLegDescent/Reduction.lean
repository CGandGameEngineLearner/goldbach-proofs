import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.ReductionNormal
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.ReductionGeo

namespace GD

theorem reduction {k F L Ω I : Type} [Field k] [Field F] [Field L] [Field Ω]
    [Algebra k L] [Algebra k Ω] [IsAlgClosed Ω]
    (j : F →+* L) (t : F) (u : I → L →ₐ[k] Ω)
    (halg : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => u i (j t)))) z)
    (φ : L ≃ₐ[k] L) (D : Subgroup ((Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)))
    (hD : ∀ g, g ∈ D ↔ (∀ z : Ω, IsAlgebraic k z → g.1 z = z) ∧
      ∀ i a, g.1 (u i (j a)) = u i ((φ ^ Multiplicative.toAdd (g.2 i)) (j a)))
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) (ρ : D →* Matrix (Fin n) (Fin n) E)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Ω, ∀ g : D, g.val.2 = 1 →
      (∀ z ∈ S, g.val.1 z = z) → ∀ a b, ‖(ρ g - 1) a b‖ < ε)
    (g : D) (hg : g.val.2 = 1) (hρ : ρ g ≠ 1) :
    ∃ (z : Ω) (S : Finset Ω), g.val.1 z ≠ z ∧
      ∀ h : D, h.val.2 = 1 → (∀ x ∈ S, h.val.1 x = x) →
        ∀ d : D, h.val.1 (d.val.1 z) = d.val.1 z := by
  let A := {x : Ω | IsAlgebraic k x ∨ ∃ i a, x = u i (j a)}
  have hle : Algebra.adjoin k (Set.range (fun i => u i (j t))) ≤ Algebra.adjoin k A := by
    apply Algebra.adjoin_mono
    rintro _ ⟨i, rfl⟩
    exact Or.inr ⟨i, t, rfl⟩
  obtain ⟨P, hP, hm⟩ := geoBase (k := k) A (fun z =>
    (halg z).tower_top_of_subalgebra_le hle)
  have hfix (σ : Gal(Ω/k)) : σ ∈ P.fixingSubgroup ↔ (σ, 1) ∈ D := by
    rw [hm, hD]
    constructor
    · intro h
      refine ⟨fun x hx => h x (Or.inl hx), fun i a => ?_⟩
      simpa using h _ (Or.inr ⟨i, a, rfl⟩)
    · rintro ⟨h, h'⟩ x (hx | ⟨i, a, rfl⟩)
      · exact h x hx
      · simpa using h' i a
  let deg := (MonoidHom.snd (Ω ≃ₐ[k] Ω) (I → Multiplicative ℤ)).comp D.subtype
  let G := deg.ker
  have hG (a : D) : a ∈ G ↔ a.val.2 = 1 := Iff.rfl
  obtain ⟨e, he⟩ := geoEquiv D G hG P hfix
  have hc' : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Ω, ∀ a : G,
      (∀ z ∈ S, e a z = z) → ∀ i j, ‖(ρ a.val - 1) i j‖ < ε := by
    intro ε hε
    obtain ⟨S, hS⟩ := hc ε hε
    exact ⟨S, fun a ha => hS a.val a.property (by simpa only [he] using ha)⟩
  obtain ⟨z, S, hz, hS⟩ := normalWitness G e ℓ E n ρ hc' ⟨g, hg⟩ hρ
  rw [he] at hz
  refine ⟨z, S, hz, fun h hh hf d => ?_⟩
  let w : G := ⟨d⁻¹ * h * d, (inferInstance : G.Normal).conj_mem' h hh d⟩
  have hw := hS ⟨h, hh⟩ (by simpa only [he] using hf) w ⟨d, rfl⟩
  rw [he] at hw
  change d.val.1.symm (h.val.1 (d.val.1 z)) = z at hw
  exact d.val.1.symm_apply_eq.mp hw

end GD
