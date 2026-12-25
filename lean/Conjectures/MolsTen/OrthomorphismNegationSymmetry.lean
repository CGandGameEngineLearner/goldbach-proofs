import Mathlib



theorem Conjectures.MolsTen.OrthomorphismNegationSymmetry : (∀ (G : Type) [AddCommGroup G] (θ : G → G), (∀ x y : G, θ x = θ y → x = y) → (∀ x y : G, θ x - x = θ y - y → x = y) → ∃ η : G → G, (∀ x : G, η x = -θ (-x)) ∧ (∀ x y : G, η x = η y → x = y) ∧ (∀ x y : G, η x - x = η y - y → x = y) ∧ (∀ x : G, -η (-x) = θ x)) := by
  intro G _ θ inj diff
  refine ⟨fun x => -θ (-x),fun _ => rfl,
    fun _ _ h => neg_injective (inj _ _ (neg_injective h)),?_,fun x => by simp⟩
  intro x y h
  apply neg_injective
  apply diff
  simpa [sub_eq_add_neg, add_comm] using congrArg Neg.neg h
