import Mathlib



theorem Conjectures.MolsTen.AlbertLoopIsotopeGroup : (∀ (ι G : Type) [Group G] (X : ι → ι → ι) (e : ι) (α β γ : ι → G), (∀ x : ι, X e x = x) → (∀ x : ι, X x e = x) → Function.Bijective α → Function.Bijective β → Function.Bijective γ → (∀ x y : ι, γ (X x y) = α x * β y) → (∃ φ : ι → G, Function.Bijective φ ∧ ∀ x y : ι, φ (X x y) = φ x * φ y) ∧ ∀ x y z : ι, X (X x y) z = X x (X y z)) := by
  intro ι G _ X e α β γ l r ha _ _ h
  let f := fun x => (α e)⁻¹ * α x
  have bij : Function.Bijective f := (Equiv.mulLeft (α e)⁻¹).bijective.comp ha
  have eq (x) : α x * β e = γ x := by rw [← h, r]
  have mul (x y) : f (X x y) = f x * f y := by
    apply mul_right_cancel (b := β e)
    dsimp [f]
    rw [mul_assoc, eq, h, mul_assoc _ _ (β e), mul_assoc ((α e)⁻¹) (α y), eq,
      ← l y, h e, l, inv_mul_cancel_left, mul_assoc]
  refine ⟨⟨f,bij,mul⟩,?_⟩
  intro x y z
  apply bij.1
  rw [mul,mul,mul,mul,mul_assoc]
