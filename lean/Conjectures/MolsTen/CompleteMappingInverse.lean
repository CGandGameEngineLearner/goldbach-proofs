import Mathlib

theorem Conjectures.MolsTen.CompleteMappingInverse : ∀ (G : Type) [AddCommGroup G] [Fintype G] (φ : G → G), (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) → (∀ r₁ r₂ : G, φ r₁ - r₁ = φ r₂ - r₂ → r₁ = r₂) → ∃ ψ : G → G, (∀ r₁ r₂ : G, ψ r₁ = ψ r₂ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, ψ r₁ - r₁ = ψ r₂ - r₂ → r₁ = r₂) ∧ (∀ r : G, ψ (φ r) = r) ∧ (∀ r : G, φ (ψ r) = r) := by
  intro G _ _ φ hφ hθ
  have hbij : Function.Bijective φ :=
    Finite.injective_iff_bijective.mp (fun r₁ r₂ h => hφ r₁ r₂ h)
  let e : G ≃ G := Equiv.ofBijective φ hbij
  refine ⟨e.symm, fun r₁ r₂ h => e.symm.injective h, ?_, ?_, ?_⟩
  · intro a b h
    have ha : φ (e.symm a) = a := e.apply_symm_apply a
    have hb : φ (e.symm b) = b := e.apply_symm_apply b
    have h2 : φ (e.symm a) - e.symm a = φ (e.symm b) - e.symm b := by
      rw [ha, hb]
      calc a - e.symm a = -(e.symm a - a) := by abel
      _ = -(e.symm b - b) := by rw [h]
      _ = b - e.symm b := by abel
    have he : e.symm a = e.symm b := hθ (e.symm a) (e.symm b) h2
    have h3 := congrArg e he
    simpa using h3
  · intro r
    exact e.symm_apply_apply r
  · intro r
    exact e.apply_symm_apply r
