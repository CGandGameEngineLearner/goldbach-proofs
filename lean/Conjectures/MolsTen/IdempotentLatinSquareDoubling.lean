import Mathlib



theorem Conjectures.MolsTen.IdempotentLatinSquareDoubling : (∀ (G : Type) [AddCommGroup G] [Fintype G], (∀ x y : G, x + x = y + y → x = y) → ∃ X : G → G → G, (∀ r c₁ c₂ : G, X r c₁ = X r c₂ → c₁ = c₂) ∧ (∀ r₁ r₂ c : G, X r₁ c = X r₂ c → r₁ = r₂) ∧ (∀ x : G, X x x = x) ∧ (∀ x y : G, X x y = X y x)) := by
  intro G _ _ h
  let d := Equiv.ofBijective (fun x : G => x+x)
    ⟨fun {x y} => h x y, Finite.surjective_of_injective (fun {x y} => h x y)⟩
  refine ⟨fun r c => d.symm (r+c),fun _ _ _ e => add_left_cancel (d.symm.injective e),
    fun _ _ _ e => add_right_cancel (d.symm.injective e),fun x => d.symm_apply_apply x,?_⟩
  exact fun x y => congrArg d.symm (add_comm x y)
