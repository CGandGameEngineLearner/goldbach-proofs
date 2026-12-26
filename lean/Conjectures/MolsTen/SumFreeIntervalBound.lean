import Mathlib

theorem Conjectures.MolsTen.SumFreeIntervalBound : ∀ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a ≤ n) → (∀ a ∈ A, ∀ b ∈ A, a + b ∉ A) → 2 * A.card ≤ n + 1 := by
  intro n A hA hfree
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  set m := A.max' hne with hm
  have hmA : m ∈ A := A.max'_mem hne
  have hmle : m ≤ n := (hA m hmA).2
  set B := A.image (fun a => m - a) with hB
  have hBcard : B.card = A.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    simp only [] at hab
    have ha' : a ≤ m := A.le_max' a ha
    have hb' : b ≤ m := A.le_max' b hb
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [hB, Finset.mem_image] at hxB
    obtain ⟨a, haA, hax⟩ := hxB
    have hsum : x + a = m := by
      have ha' : a ≤ m := A.le_max' a haA
      omega
    exact hfree x hxA a haA (hsum.symm ▸ hmA)
  have hsub : A ∪ B ⊆ Finset.Icc 0 n := by
    intro x hx
    simp only [Finset.mem_union] at hx
    simp only [Finset.mem_Icc, Nat.zero_le, true_and]
    rcases hx with hxA | hxB
    · exact (hA x hxA).2
    · simp only [hB, Finset.mem_image] at hxB
      obtain ⟨a, _, rfl⟩ := hxB
      omega
  calc 2 * A.card = A.card + B.card := by rw [hBcard]; omega
    _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Finset.Icc 0 n).card := Finset.card_le_card hsub
    _ = n + 1 := by simp [Nat.card_Icc]
