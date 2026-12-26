import Mathlib

theorem Conjectures.MolsTen.SylvesterRankInequality : ∀ (𝕜 V W U : Type) [Field 𝕜] [AddCommGroup V] [AddCommGroup W] [AddCommGroup U] [Module 𝕜 V] [Module 𝕜 W] [Module 𝕜 U] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W] [FiniteDimensional 𝕜 U] (f : W →ₗ[𝕜] U) (g : V →ₗ[𝕜] W), Module.finrank 𝕜 (LinearMap.range f) + Module.finrank 𝕜 (LinearMap.range g) ≤ Module.finrank 𝕜 W + Module.finrank 𝕜 (LinearMap.range (f ∘ₗ g)) := by
  intro 𝕜 V W U _ _ _ _ _ _ _ _ _ _ f g
  let h : LinearMap.range g →ₗ[𝕜] U := f.domRestrict (LinearMap.range g)
  have hrange : LinearMap.range h = LinearMap.range (f ∘ₗ g) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨v, hv⟩ := x.2
      exact ⟨v, by simp [h, hv]⟩
    · rintro ⟨v, rfl⟩
      exact ⟨⟨g v, ⟨v, rfl⟩⟩, by simp [h]⟩
  let φ : LinearMap.ker h →ₗ[𝕜] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f)
      ((Submodule.subtype (LinearMap.range g)).comp (Submodule.subtype (LinearMap.ker h)))
      (by
        intro y
        have hy : f y.1.1 = 0 := y.2
        exact hy)
  have hφinj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    have hval : a.1.1 = b.1.1 := congrArg (fun y : LinearMap.ker f => y.1) hab
    exact hval
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker h
  have h3 := LinearMap.finrank_le_finrank_of_injective hφinj
  rw [hrange] at h2
  omega
