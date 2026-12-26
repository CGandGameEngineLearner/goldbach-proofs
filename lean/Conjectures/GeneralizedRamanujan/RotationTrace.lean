import Mathlib

theorem Conjectures.GeneralizedRamanujan.RotationTrace : (by
  classical
  exact ∀ (I : Type) [Fintype I] [DecidableEq I] (r : Equiv.Perm I) (m : I → ℕ) (A : Matrix (Σ i, Fin (m i)) (Σ i, Fin (m i)) ℂ), (∀ i j, i.1 ≠ r j.1 → A i j=0) → A.trace = ∑ i ∈ Finset.univ.filter (fun i => r i=i), ∑ k : Fin (m i), A ⟨i,k⟩ ⟨i,k⟩) := by
  intro I _ _ r m A h
  change (∑ i, A i i) = _
  rw [Fintype.sum_sigma]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hn
  have hh : r i ≠ i := fun he => hn (Finset.mem_filter.mpr ⟨hi, he⟩)
  exact Finset.sum_eq_zero fun k _ => h ⟨i,k⟩ ⟨i,k⟩ (Ne.symm hh)
