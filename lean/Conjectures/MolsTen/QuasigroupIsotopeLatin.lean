import Mathlib

theorem Conjectures.MolsTen.QuasigroupIsotopeLatin : ∀ (Q : Type) (op : Q → Q → Q), (∀ x : Q, Function.Bijective (op x)) → (∀ y : Q, Function.Bijective (fun x => op x y)) → ∀ α β γ : Q ≃ Q, (∀ x : Q, Function.Bijective (fun y => γ.symm (op (α x) (β y)))) ∧ (∀ y : Q, Function.Bijective (fun x => γ.symm (op (α x) (β y)))) := by
  intro Q op hleft hright α β γ
  constructor
  · intro x
    exact (Equiv.bijective γ.symm).comp ((hleft (α x)).comp (Equiv.bijective β))
  · intro y
    exact (Equiv.bijective γ.symm).comp ((hright (β y)).comp (Equiv.bijective α))
