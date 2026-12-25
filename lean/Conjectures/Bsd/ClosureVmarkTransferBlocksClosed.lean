import Mathlib
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureVmarkTransferBlocksClosed : (∀ l r : Finset ℕ, (Conjectures.Bsd.SeedC04.WallDom.rat (l ∪ r)).MarkClosed (Conjectures.Bsd.SeedC04.WallDom.rat l).Valid) := by
  intro l r
  refine ⟨⟨⟨fun i j h => absurd rfl h, fun i j h => absurd rfl h⟩,
    fun i j => zero_mem _⟩, ?_, ?_⟩
  · intro H H' hH hH'
    refine ⟨⟨fun i j h => ?_, fun i j h => ?_⟩,
      fun i j => add_mem (hH.2 i j) (hH'.2 i j)⟩
    · by_contra hi
      apply h
      have e1 : H i j = 0 := by
        by_contra e0; exact hi (hH.1.1 e0)
      have e2 : H' i j = 0 := by
        by_contra e0; exact hi (hH'.1.1 e0)
      simp [e1, e2]
    · by_contra hj
      apply h
      have e1 : H i j = 0 := by
        by_contra e0; exact hj (hH.1.2 e0)
      have e2 : H' i j = 0 := by
        by_contra e0; exact hj (hH'.1.2 e0)
      simp [e1, e2]
  · intro A H hA hH
    refine ⟨⟨fun i j h => ?_, fun i j h => ?_⟩,
      fun i j => add_mem (hA.2 i j) (hH.2 i j)⟩
    · by_contra hi
      apply h
      have e1 : A i j = 0 := by
        by_contra e0; exact hi (hA.1.1 e0)
      have e2 : H i j = 0 := by
        by_contra e0
        exact hi (Finset.mem_union_left r (hH.1.1 e0))
      simp [e1, e2]
    · by_contra hj
      apply h
      have e1 : A i j = 0 := by
        by_contra e0; exact hj (hA.1.2 e0)
      have e2 : H i j = 0 := by
        by_contra e0
        exact hj (Finset.mem_union_left r (hH.1.2 e0))
      simp [e1, e2]
