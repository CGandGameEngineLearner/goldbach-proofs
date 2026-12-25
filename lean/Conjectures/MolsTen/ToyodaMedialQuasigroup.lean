import Mathlib

theorem Conjectures.MolsTen.ToyodaMedialQuasigroup : ∀ (G : Type) [AddCommGroup G] (φ ψ : G ≃+ G) (c : G), (∀ x : G, φ (ψ x) = ψ (φ x)) → (∀ x y u v : G, φ (φ x + ψ y + c) + ψ (φ u + ψ v + c) + c = φ (φ x + ψ u + c) + ψ (φ y + ψ v + c) + c) ∧ (∀ x : G, Function.Bijective (fun y => φ x + ψ y + c)) ∧ (∀ y : G, Function.Bijective (fun x => φ x + ψ y + c)) := by
  intro G _ φ ψ c hcomm
  refine ⟨?_, ?_, ?_⟩
  · intro x y u v
    simp only [map_add]
    rw [hcomm y, hcomm u]
    abel
  · intro x
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z => ψ.symm (z - c - φ x), ?_, ?_⟩
    · intro y
      show ψ.symm (φ x + ψ y + c - c - φ x) = y
      have e : φ x + ψ y + c - c - φ x = ψ y := by abel
      rw [e]
      simp
    · intro z
      show φ x + ψ (ψ.symm (z - c - φ x)) + c = z
      simp only [AddEquiv.apply_symm_apply]
      abel
  · intro y
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun z => φ.symm (z - c - ψ y), ?_, ?_⟩
    · intro x
      show φ.symm (φ x + ψ y + c - c - ψ y) = x
      have e : φ x + ψ y + c - c - ψ y = φ x := by abel
      rw [e]
      simp
    · intro z
      show φ (φ.symm (z - c - ψ y)) + ψ y + c = z
      simp only [AddEquiv.apply_symm_apply]
      abel
