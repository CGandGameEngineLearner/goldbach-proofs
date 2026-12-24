import Mathlib

theorem Conjectures.CenterManuscripts.NodeBoundaryPadding : (by
  classical
  exact ∀ (X : Type) (B : Finset X), B.Nonempty → ∃ l : List X, l.toFinset = B ∧ l.length = max 3 B.card ∧ ∀ x ∈ B, 1 ≤ l.count x) := by
  classical
  rintro X B ⟨a, ha⟩
  refine ⟨B.toList ++ List.replicate (3 - B.card) a, ?_, ?_, ?_⟩
  · ext x
    simp only [List.mem_toFinset, List.mem_append, Finset.mem_toList,
      List.mem_replicate]
    exact ⟨fun h => h.elim id (fun p => p.2.symm ▸ ha), Or.inl⟩
  · rw [List.length_append, List.length_replicate, Finset.length_toList]
    omega
  · intro x hx
    exact List.count_pos_iff.mpr (List.mem_append_left _ (Finset.mem_toList.mpr hx))
