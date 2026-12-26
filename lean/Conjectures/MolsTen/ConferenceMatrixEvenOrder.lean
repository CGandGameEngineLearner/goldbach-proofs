import Mathlib

theorem Conjectures.MolsTen.ConferenceMatrixEvenOrder : ∀ (n : ℕ) (C : Fin n → Fin n → ℤ), (∀ i : Fin n, C i i = 0) → (∀ i j : Fin n, i ≠ j → C i j = 1 ∨ C i j = -1) → (∀ i j : Fin n, i ≠ j → ∑ t : Fin n, C i t * C j t = 0) → (∃ i j : Fin n, i ≠ j) → Even n := by
  intro n C hdiag hoff horth ⟨i, j, hij⟩
  classical
  set S := (Finset.univ.erase i).erase j with hS
  have hprod : ∀ t ∈ S, C i t * C j t = 1 ∨ C i t * C j t = -1 := by
    intro t ht
    rw [hS, Finset.mem_erase, Finset.mem_erase] at ht
    have h1 := hoff i t (Ne.symm ht.2.1)
    have h2 := hoff j t (Ne.symm ht.1)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hsumS : ∑ t ∈ S, C i t * C j t = 0 := by
    have h := horth i j hij
    rw [← h]
    apply Finset.sum_subset
    · intro t ht
      rw [hS] at ht
      exact Finset.mem_univ t
    · intro t _ htS
      by_cases hti : t = i
      · rw [hti, hdiag i]; ring
      · by_cases htj : t = j
        · rw [htj, hdiag j]; ring
        · exfalso
          apply htS
          rw [hS, Finset.mem_erase, Finset.mem_erase]
          exact ⟨htj, hti, Finset.mem_univ t⟩
  set P := S.filter (fun t => C i t * C j t = 1) with hP
  have hsplit := Finset.sum_filter_add_sum_filter_not S
    (fun t => C i t * C j t = 1) (fun t => C i t * C j t)
  rw [hsumS] at hsplit
  have hPsum : ∑ t ∈ P, C i t * C j t = P.card := by
    rw [hP]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) ?_]
    · simp
    · intro t ht
      rw [Finset.mem_filter] at ht
      exact ht.2
  have hQsum : ∑ t ∈ S.filter (fun t => ¬ C i t * C j t = 1), C i t * C j t
      = -((S.filter (fun t => ¬ C i t * C j t = 1)).card : ℤ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) ?_]
    · simp
    · intro t ht
      rw [Finset.mem_filter] at ht
      rcases hprod t ht.1 with h | h
      · exact absurd h ht.2
      · exact h
  rw [← hP] at hsplit
  rw [hPsum, hQsum] at hsplit
  have hPQ : P.card = (S.filter (fun t => ¬ C i t * C j t = 1)).card := by
    have h : (P.card : ℤ)
        = ((S.filter (fun t => ¬ C i t * C j t = 1)).card : ℤ) := by linarith
    exact_mod_cast h
  have hcardS : S.card + 2 = n := by
    rw [hS, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
      Finset.card_univ, Fintype.card_fin]
    · have h2 : 2 ≤ n := by
        have hle := Finset.card_le_card (s := ({i, j} : Finset (Fin n)))
          (t := Finset.univ) (Finset.subset_univ _)
        rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at hle
        exact hle
      omega
    · exact Finset.mem_univ i
    · rw [Finset.mem_erase]
      exact ⟨Ne.symm hij, Finset.mem_univ j⟩
  have hPQsum : P.card + (S.filter (fun t => ¬ C i t * C j t = 1)).card = S.card := by
    rw [hP, Finset.card_filter_add_card_filter_not]
  exact ⟨P.card + 1, by omega⟩
