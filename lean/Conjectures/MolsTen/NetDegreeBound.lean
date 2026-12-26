import Mathlib

theorem Conjectures.MolsTen.NetDegreeBound : ∀ (α : Type) [Fintype α] [DecidableEq α] (n r : ℕ) (p : α) (L : Fin r → Finset α), Fintype.card α = n * n → 2 ≤ n → (∀ i : Fin r, (L i).card = n) → (∀ i : Fin r, p ∈ L i) → (∀ i j : Fin r, ∀ x : α, x ∈ L i → x ∈ L j → i = j ∨ x = p) → r ≤ n + 1 := by
  intro α _ _ n r p L hcard hn hLcard hp hinter
  classical
  set S := Finset.univ.biUnion (fun i : Fin r => (L i).erase p) with hS
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      ∀ j ∈ (Finset.univ : Finset (Fin r)), i ≠ j →
      Disjoint ((L i).erase p) ((L j).erase p) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_erase] at hxi hxj
    rcases hinter i j x hxi.2 hxj.2 with h | h
    · exact hij h
    · exact hxi.1 h
  have hScard : S.card = r * (n - 1) := by
    rw [hS, Finset.card_biUnion hdisj]
    calc ∑ i : Fin r, ((L i).erase p).card
        = ∑ _i : Fin r, (n - 1) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.card_erase_of_mem (hp i), hLcard i]
      _ = r * (n - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hSsub : S ⊆ Finset.univ.erase p := by
    intro x hx
    rw [hS] at hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
    obtain ⟨i, hi⟩ := hx
    rw [Finset.mem_erase] at hi ⊢
    exact ⟨hi.1, Finset.mem_univ x⟩
  have hle : r * (n - 1) ≤ n * n - 1 := by
    have h := Finset.card_le_card hSsub
    rw [hScard, Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ, hcard] at h
    exact h
  have hfact : n * n - 1 = (n + 1) * (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have : (m + 2) * (m + 2) - 1 = (m + 3) * (m + 1) := by
      rw [Nat.sub_eq_iff_eq_add (by
        have hpos := Nat.mul_pos (m := m + 2) (n := m + 2) (by omega) (by omega)
        omega : 1 ≤ (m + 2) * (m + 2))]
      ring
    simpa using this
  rw [hfact] at hle
  exact Nat.le_of_mul_le_mul_right hle (by omega : 0 < n - 1)
