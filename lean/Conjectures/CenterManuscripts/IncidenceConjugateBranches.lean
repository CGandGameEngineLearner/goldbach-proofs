import Mathlib

theorem Conjectures.CenterManuscripts.IncidenceConjugateBranches : (by
  classical
  exact ∀ (A : Type) [Field A] [Algebra ℚ A] [FiniteDimensional ℚ A], 2 ≤ Module.finrank ℚ A → let K := AlgebraicClosure ℚ; ∀ (X : Type) [MulAction (K ≃ₐ[ℚ] K) X] (g : X → K × K) (j : Finset X → (A →ₐ[ℚ] K)), (∀ (σ : K ≃ₐ[ℚ] K) (P : X), g (σ • P) = (σ (g P).1, σ (g P).2)) → (∀ (u : ℚ × ℚ) (T : Finset X), (↑T : Set X) = {P | g P = (algebraMap ℚ K u.1, algebraMap ℚ K u.2)} → T.card = 2 → ∀ (σ : K ≃ₐ[ℚ] K) (a : A), j (T.image (fun P => σ • P)) a = σ (j T a)) → ∀ (u : ℚ × ℚ) (T : Finset X), (↑T : Set X) = {P | g P = (algebraMap ℚ K u.1, algebraMap ℚ K u.2)} → T.card ≠ 2) := by
  classical
  intro A _ _ _ hd K X _ g j hg hj u T hT hcard
  have perm (σ : K ≃ₐ[ℚ] K) : T.image (fun P => σ • P) = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro P hP
      obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hP
      change Q ∈ (↑T : Set X) at hQ
      change σ • Q ∈ (↑T : Set X)
      rw [hT] at hQ ⊢
      simp only [Set.mem_setOf_eq] at hQ ⊢
      rw [hg,hQ]
      simp
    · rw [Finset.card_image_of_injective _ (MulAction.injective σ)]
  have surj : Function.Surjective (algebraMap ℚ A) := by
    intro a
    have h : j T a ∈ Set.range (algebraMap ℚ K) := by
      apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
      intro σ
      have e := hj u T hT hcard σ a
      rw [perm] at e
      exact e.symm
    obtain ⟨q,hq⟩ := h
    exact ⟨q,(j T).injective ((j T).commutes q |>.trans hq)⟩
  have he := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    (show Function.Bijective (algebraMap ℚ A) from ⟨(algebraMap ℚ A).injective,surj⟩)
  omega
