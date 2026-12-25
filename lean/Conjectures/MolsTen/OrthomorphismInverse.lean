
import Mathlib

theorem Conjectures.MolsTen.OrthomorphismInverse : ∀ (G : Type) [Group G] (θ : G → G), (∀ a b : G, θ a = θ b → a = b) → (∀ y : G, ∃ x : G, θ x = y) → (∀ a b : G, a⁻¹ * θ a = b⁻¹ * θ b → a = b) → ∃ ψ : G → G, (∀ x : G, ψ (θ x) = x) ∧ (∀ y : G, θ (ψ y) = y) ∧ (∀ a b : G, ψ a = ψ b → a = b) ∧ (∀ a b : G, a⁻¹ * ψ a = b⁻¹ * ψ b → a = b) := by
  intro G _ theta hinj hsurj horth
  let e : G ≃ G := Equiv.ofBijective theta ⟨fun a b h => hinj a b h, hsurj⟩
  have he : ∀ x : G, e x = theta x := fun x => rfl
  refine ⟨e.symm, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← he x]
    exact e.symm_apply_apply x
  · intro y
    exact e.apply_symm_apply y
  · intro a b h
    exact e.symm.injective h
  · intro a b h
    set x : G := e.symm a with hxdef
    set y : G := e.symm b with hydef
    have hx : e x = a := e.apply_symm_apply a
    have hy : e y = b := e.apply_symm_apply b
    have h' : (e x)⁻¹ * x = (e y)⁻¹ * y := by
      rw [hx, hy]
      exact h
    have hphi : x⁻¹ * theta x = y⁻¹ * theta y := by
      have h2 : x⁻¹ * e x = y⁻¹ * e y := by
        have hinv := congrArg Inv.inv h'
        simpa [mul_inv_rev] using hinv
      simpa [he] using h2
    have hxy : x = y := horth x y hphi
    rw [← hx, ← hy, hxy]
