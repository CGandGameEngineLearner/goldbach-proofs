import Mathlib

theorem Conjectures.MolsTen.LatinAutotopismClosure : (∀ (Q : Type) (op : Q → Q → Q) (α β γ α' β' γ' : Q ≃ Q), (∀ x y : Q, γ (op x y) = op (α x) (β y)) → (∀ x y : Q, γ' (op x y) = op (α' x) (β' y)) → (∀ x y : Q, (γ.trans γ') (op x y) = op ((α.trans α') x) ((β.trans β') y)) ∧ (∀ x y : Q, γ.symm (op x y) = op (α.symm x) (β.symm y))) := by
  intro Q op α β γ α' β' γ' h1 h2
  constructor
  · intro x y
    simp only [Equiv.trans_apply]
    rw [h1, h2]
  · intro x y
    have h := h1 (α.symm x) (β.symm y)
    simp only [Equiv.apply_symm_apply] at h
    rw [← h]
    simp
