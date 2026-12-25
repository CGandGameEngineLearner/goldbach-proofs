import Mathlib

theorem Conjectures.MolsTen.DualCodeDimension : ∀ (F : Type) [Field F] (n : ℕ) (C : Submodule F (Fin n → F)), Module.finrank F C + Module.finrank F C.dualAnnihilator = n ∧ C.dualAnnihilator.dualAnnihilator = Module.mapEvalEquiv F (Fin n → F) C := by
  intro F _ n C
  constructor
  · have h := Subspace.finrank_add_finrank_dualAnnihilator_eq C
    simpa using h
  · exact Subspace.dualAnnihilator_dualAnnihilator_eq C
