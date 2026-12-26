import Mathlib

theorem Conjectures.MolsTen.SpreadPartitionCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (z : α) (b s : ℕ) (B : Fin b → Finset α), (∀ i : Fin b, (B i).card = s) → (∀ i : Fin b, z ∈ B i) → (∀ i j : Fin b, i ≠ j → ∀ x : α, x ∈ B i → x ∈ B j → x = z) → (∀ x : α, ∃ i : Fin b, x ∈ B i) → b * (s - 1) = Fintype.card α - 1 := by
  intro α _ _ z b s B hcard hz hinter hcover
  classical
  set S := Finset.univ.biUnion (fun i : Fin b => (B i).erase z) with hS
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin b)),
      ∀ j ∈ (Finset.univ : Finset (Fin b)), i ≠ j →
      Disjoint ((B i).erase z) ((B j).erase z) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_erase] at hxi hxj
    exact hxi.1 (hinter i j hij x hxi.2 hxj.2)
  have hScard : S.card = b * (s - 1) := by
    rw [hS, Finset.card_biUnion hdisj]
    calc ∑ i : Fin b, ((B i).erase z).card
        = ∑ _i : Fin b, (s - 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_erase_of_mem (hz i), hcard i]
      _ = b * (s - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hSeq : S = Finset.univ.erase z := by
    ext x
    constructor
    · intro hx
      rw [hS] at hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      obtain ⟨i, hi⟩ := hx
      rw [Finset.mem_erase] at hi ⊢
      exact ⟨hi.1, Finset.mem_univ x⟩
    · intro hx
      rw [Finset.mem_erase] at hx
      obtain ⟨i, hi⟩ := hcover x
      rw [hS]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, Finset.mem_erase.mpr ⟨hx.1, hi⟩⟩
  rw [hSeq, Finset.card_erase_of_mem (Finset.mem_univ z),
    Finset.card_univ] at hScard
  exact hScard.symm
