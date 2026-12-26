import Mathlib

theorem Conjectures.MolsTen.ShermanMorrisonUpdate : ∀ (𝕜 V : Type) [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] (T S : V →ₗ[𝕜] V) (u : V) (φ : V →ₗ[𝕜] 𝕜), T ∘ₗ S = LinearMap.id → S ∘ₗ T = LinearMap.id → 1 + φ (S u) ≠ 0 → (T + φ.smulRight u) ∘ₗ (S - (1 + φ (S u))⁻¹ • (φ.comp S).smulRight (S u)) = LinearMap.id ∧ (S - (1 + φ (S u))⁻¹ • (φ.comp S).smulRight (S u)) ∘ₗ (T + φ.smulRight u) = LinearMap.id := by
  intro 𝕜 V _ _ _ T S u φ hTS hST hd
  have hTS' : ∀ x, T (S x) = x := fun x => by
    have hcongr := LinearMap.congr_fun hTS x
    simpa using hcongr
  have hST' : ∀ x, S (T x) = x := fun x => by
    have hcongr := LinearMap.congr_fun hST x
    simpa using hcongr
  constructor
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      map_add, map_sub, map_smul, smul_eq_mul]
    rw [hTS' x, hTS' u]
    have hcoef : φ (S x) - (1 + φ (S u))⁻¹ * φ (S x) * (1 + φ (S u)) = 0 := by
      field_simp
      ring
    calc x + φ (S x) • u - (1 + φ (S u))⁻¹ • φ (S x) • (u + φ (S u) • u)
        = x + (φ (S x) - (1 + φ (S u))⁻¹ * φ (S x) * (1 + φ (S u))) • u := by
          module
      _ = x := by rw [hcoef, zero_smul, add_zero]
  · ext x
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      map_add, map_sub, map_smul, smul_eq_mul]
    rw [hST' x]
    have hcoef : φ x - (1 + φ (S u))⁻¹ * φ x * (1 + φ (S u)) = 0 := by
      field_simp
      ring
    calc x - (1 + φ (S u))⁻¹ • φ x • S u + φ x • (S u - (1 + φ (S u))⁻¹ • φ (S u) • S u)
        = x + (φ x - (1 + φ (S u))⁻¹ * φ x * (1 + φ (S u))) • S u := by
          module
      _ = x := by rw [hcoef, zero_smul, add_zero]
