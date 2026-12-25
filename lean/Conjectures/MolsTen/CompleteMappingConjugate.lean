import Mathlib



theorem Conjectures.MolsTen.CompleteMappingConjugate : (∀ (G : Type) [Group G] (φ : G → G) (a : G), (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) → (∀ r₁ r₂ : G, φ r₁ * r₁⁻¹ = φ r₂ * r₂⁻¹ → r₁ = r₂) → (∀ r₁ r₂ : G, a * φ (a⁻¹ * r₁ * a) * a⁻¹ = a * φ (a⁻¹ * r₂ * a) * a⁻¹ → r₁ = r₂) ∧ (∀ r₁ r₂ : G, (a * φ (a⁻¹ * r₁ * a) * a⁻¹) * r₁⁻¹ = (a * φ (a⁻¹ * r₂ * a) * a⁻¹) * r₂⁻¹ → r₁ = r₂)) := by
  intro G _ φ a hi hd
  have inj (x y : G) (h : a⁻¹ * x * a = a⁻¹ * y * a) : x = y :=
    mul_left_cancel (mul_right_cancel h)
  constructor
  · exact fun x y h => inj x y (hi _ _ (mul_left_cancel (mul_right_cancel h)))
  · intro x y e
    apply inj
    apply hd
    calc
      _ = a⁻¹ * (a * φ (a⁻¹*x*a) * a⁻¹ * x⁻¹) * a := by group
      _ = a⁻¹ * (a * φ (a⁻¹*y*a) * a⁻¹ * y⁻¹) * a := by rw [e]
      _ = _ := by group
