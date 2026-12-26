import Mathlib

theorem Conjectures.MolsTen.ErdosSzekeresPigeonholeCore : (∀ (n r s : ℕ) (a b : Fin n → ℕ), (∀ i, a i < r) → (∀ i, b i < s) → (∀ i j, a i = a j → b i = b j → i = j) → n ≤ r * s) := by
  intro n r s a b ha hb inj
  let f : Fin n → Fin r × Fin s := fun i => (⟨a i,ha i⟩,⟨b i,hb i⟩)
  have hf : Function.Injective f := fun i j e => inj i j
    (congrArg (fun p : Fin r × Fin s => p.1.val) e)
    (congrArg (fun p : Fin r × Fin s => p.2.val) e)
  simpa using Fintype.card_le_of_injective f hf
