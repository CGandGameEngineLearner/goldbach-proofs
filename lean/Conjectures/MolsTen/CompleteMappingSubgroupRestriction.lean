import Mathlib

theorem Conjectures.MolsTen.CompleteMappingSubgroupRestriction : ∀ (G : Type) [Group G] [Fintype G] (H : Subgroup G) (φ : G → G), (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) → (∀ r₁ r₂ : G, φ r₁ * r₁⁻¹ = φ r₂ * r₂⁻¹ → r₁ = r₂) → (∀ x : G, x ∈ H → φ x ∈ H) → (∃ ψ : H → H, (∀ x : H, (ψ x : G) = φ (x : G)) ∧ (∀ x y : H, ψ x = ψ y → x = y) ∧ (∀ x y : H, ψ x * x⁻¹ = ψ y * y⁻¹ → x = y)) ∧ (∀ x : G, x ∉ H → φ x ∉ H) := by
  intro G _ _ H φ hφ hθ hφH
  set ψ : H → H := fun x => ⟨φ (x : G), hφH (x : G) x.2⟩ with hψdef
  have hψcoe : ∀ x : H, (ψ x : G) = φ (x : G) := fun x => rfl
  have hψinj : ∀ x y : H, ψ x = ψ y → x = y := by
    intro x y h
    apply Subtype.ext
    apply hφ
    have h2 := congrArg (fun z : H => (z : G)) h
    rw [hψcoe, hψcoe] at h2
    exact h2
  have hψθ : ∀ x y : H, ψ x * x⁻¹ = ψ y * y⁻¹ → x = y := by
    intro x y h
    apply Subtype.ext
    apply hθ
    have h2 := congrArg (Subgroup.subtype H) h
    simp only [map_mul, map_inv] at h2
    change φ (x : G) * (x : G)⁻¹ = φ (y : G) * (y : G)⁻¹ at h2
    exact h2
  refine ⟨⟨ψ, hψcoe, hψinj, hψθ⟩, ?_⟩
  intro x hx hφx
  have hsurj : Function.Surjective ψ :=
    Finite.injective_iff_surjective.mp (fun x y h => hψinj x y h)
  obtain ⟨y, hy⟩ := hsurj ⟨φ x, hφx⟩
  have h2 : φ (y : G) = φ x := by
    have h3 := congrArg (fun z : H => (z : G)) hy
    rw [hψcoe] at h3
    exact h3
  have hyx : (y : G) = x := hφ (y : G) x h2
  exact hx (hyx ▸ y.2)
