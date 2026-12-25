import Mathlib

theorem Conjectures.MolsTen.CompleteMappingIsomorphismTransport : ∀ (G H : Type) [Group G] [Group H] (e : G ≃* H) (φ : G → G), (∀ a b : G, φ a = φ b → a = b) → (∀ a b : G, a * φ a = b * φ b → a = b) → ∃ ψ : H → H, (∀ y : H, ψ y = e (φ (e.symm y))) ∧ (∀ a b : H, ψ a = ψ b → a = b) ∧ (∀ a b : H, a * ψ a = b * ψ b → a = b) := by
  intro G H _ _ e φ hφ hprod
  refine ⟨fun y => e (φ (e.symm y)), fun y => rfl, ?_, ?_⟩
  · intro a b h
    change e (φ (e.symm a)) = e (φ (e.symm b)) at h
    have h2 : e.symm a = e.symm b := hφ _ _ (e.injective h)
    have h3 : e (e.symm a) = e (e.symm b) := by rw [h2]
    rwa [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h3
  · intro a b h
    change a * e (φ (e.symm a)) = b * e (φ (e.symm b)) at h
    have ha : a * e (φ (e.symm a)) = e (e.symm a * φ (e.symm a)) := by
      rw [map_mul, MulEquiv.apply_symm_apply]
    have hb : b * e (φ (e.symm b)) = e (e.symm b * φ (e.symm b)) := by
      rw [map_mul, MulEquiv.apply_symm_apply]
    rw [ha, hb] at h
    have h2 : e.symm a = e.symm b := hprod _ _ (e.injective h)
    have h3 : e (e.symm a) = e (e.symm b) := by rw [h2]
    rwa [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h3
