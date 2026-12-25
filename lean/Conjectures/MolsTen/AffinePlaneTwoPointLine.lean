import Mathlib

theorem Conjectures.MolsTen.AffinePlaneTwoPointLine : ∀ (K : Type) [Field K] (x₁ y₁ x₂ y₂ : K), x₁ ≠ x₂ → ∃! p : K × K, y₁ = p.1 * x₁ + p.2 ∧ y₂ = p.1 * x₂ + p.2 := by
  intro K _ x₁ y₁ x₂ y₂ hx
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  refine ⟨((y₁ - y₂) / (x₁ - x₂), y₁ - (y₁ - y₂) / (x₁ - x₂) * x₁), ⟨?_, ?_⟩, ?_⟩
  · ring
  · have hm : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ :=
      div_mul_cancel₀ _ hd
    linear_combination hm
  · intro p hp
    obtain ⟨m', b'⟩ := p
    obtain ⟨h1, h2⟩ := hp
    have hsub : m' * (x₁ - x₂) = y₁ - y₂ := by
      linear_combination -h1 + h2
    have hm' : m' = (y₁ - y₂) / (x₁ - x₂) := (eq_div_iff hd).mpr hsub
    subst hm'
    refine Prod.ext rfl ?_
    show b' = y₁ - (y₁ - y₂) / (x₁ - x₂) * x₁
    linear_combination -h1
