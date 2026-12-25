import Mathlib



theorem Conjectures.MolsTen.GroupSubsquareInverseClosed : (∀ (G : Type) [Group G] [DecidableEq G] (A : Finset G), (1 : G) ∈ A → (∀ a ∈ A, ∀ b ∈ A, a * b ∈ A) → ∀ a ∈ A, a⁻¹ ∈ A) := by
  intro G _ _ A h1 h a ha
  let f : A → A := fun b => ⟨a * b, h _ ha b b.property⟩
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
  obtain ⟨b,hb⟩ := Finite.surjective_of_injective hf ⟨1,h1⟩
  have e : a * b.val = 1 := congrArg Subtype.val hb
  exact (eq_inv_of_mul_eq_one_right e) ▸ b.property
