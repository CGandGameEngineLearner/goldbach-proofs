import Mathlib

theorem Conjectures.CenterManuscripts.MazurSmoothImage : (by
  classical
  exact ∀ (X Y : Type) (U B : Set X) (V : Set Y) (e : U ≃ V), B.Finite → B.ncard ≤ 16 → (U.Finite → U ⊆ B) → ∃ C : Set Y, C.Finite ∧ C.ncard ≤ 16 ∧ C ⊆ V ∧ (V.Finite → C = V)) := by
  intro X Y U B V e hB hb h
  by_cases hv : V.Finite
  · haveI := hv.fintype
    haveI : Fintype U := Fintype.ofEquiv V e.symm
    refine ⟨V, hv, ?_, Set.Subset.rfl, fun _ => rfl⟩
    have hc : V.ncard = U.ncard := by
      rw [Set.ncard_def, Set.ncard_def]
      exact Nat.card_congr e.symm
    rw [hc]
    exact (Set.ncard_le_ncard (h (Set.toFinite U)) hB).trans hb
  · exact ⟨∅, Set.finite_empty, by simp, Set.empty_subset _, fun h' => (hv h').elim⟩
