import Mathlib

theorem Conjectures.MolsTen.SteinerQuasigroupOddOrder : ∀ (n : ℕ), 0 < n → ∀ op : Fin n → Fin n → Fin n, (∀ x : Fin n, op x x = x) → (∀ x y : Fin n, op x y = op y x) → (∀ x y : Fin n, op x (op x y) = y) → Odd n := by
  intro n hn op hidem hcomm hstein
  classical
  set a : Fin n := ⟨0, hn⟩ with ha
  set f : Fin n → Fin n := op a with hf
  have hfinv : ∀ x : Fin n, f (f x) = x := fun x => hstein a x
  have hfa : f a = a := hidem a
  have hfixed : ∀ x : Fin n, f x = x → x = a := by
    intro x hx
    have h1 : op x (op x a) = a := hstein x a
    rw [hcomm x a] at h1
    -- op a x is f x, which equals x
    have h2 : op a x = x := hx
    rw [h2, hidem x] at h1
    exact h1
  set A := Finset.univ.filter (fun x : Fin n => x ≠ a ∧ x.val < (f x).val) with hA
  set B := Finset.univ.filter (fun x : Fin n => x ≠ a ∧ (f x).val < x.val) with hB
  have hcardAB : A.card = B.card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      rw [hA] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [hB]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hfxa
        apply hx.1
        have := congrArg f hfxa
        rw [hfinv x, hfa] at this
        exact this
      · rw [hfinv x]
        exact hx.2
    · intro x _ y _ hxy
      have := congrArg f hxy
      rwa [hfinv x, hfinv y] at this
    · intro y hy
      rw [hB] at hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨f y, ?_, hfinv y⟩
      rw [hA]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hfya
        apply hy.1
        have := congrArg f hfya
        rw [hfinv y, hfa] at this
        exact this
      · rw [hfinv y]
        exact hy.2
  have hunion : (Finset.univ : Finset (Fin n)) = insert a (A ∪ B) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      have hne : x.val ≠ (f x).val := by
        intro hv
        apply hxa
        apply hfixed x
        exact Fin.ext hv.symm
      rcases lt_or_gt_of_ne hne with h | h
      · left
        rw [hA]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hxa, h⟩
      · right
        rw [hB]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hxa, h⟩
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [hA] at hxA
    rw [hB] at hxB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    omega
  have haNot : a ∉ A ∪ B := by
    intro h
    rcases Finset.mem_union.mp h with h | h <;> simp [hA, hB] at h
  have hcard : n = 1 + 2 * A.card := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem haNot,
      Finset.card_union_of_disjoint hdisjAB, ← hcardAB] at h
    omega
  exact ⟨A.card, by omega⟩
