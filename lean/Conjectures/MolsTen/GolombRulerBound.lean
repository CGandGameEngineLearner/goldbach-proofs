import Mathlib

theorem Conjectures.MolsTen.GolombRulerBound : ∀ (n : ℕ) (A : Finset ℕ), A ⊆ Finset.range (n + 1) → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d → (a : ℤ) - b = c - d → a = c ∧ b = d) → A.card * (A.card - 1) ≤ 2 * n := by
  intro n A hA hdist
  classical
  set P := (A ×ˢ A).filter (fun p => p.1 ≠ p.2) with hP
  have hPcard : P.card = A.card * (A.card - 1) := by
    have hdiag : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card = A.card := by
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      · intro p hp q hq h
        simp only [Finset.mem_filter, Finset.mem_product] at hp hq
        exact Prod.ext h (by rw [← hp.2, ← hq.2, h])
      · intro a ha
        exact ⟨(a, a), by simp [ha], rfl⟩
    have hsplit : ((A ×ˢ A).filter (fun p => p.1 = p.2)).card
        + ((A ×ˢ A).filter (fun p => ¬p.1 = p.2)).card
        = (A ×ˢ A).card :=
      Finset.card_filter_add_card_filter_not _
    have hP' : (A ×ˢ A).filter (fun p => ¬p.1 = p.2) = P := rfl
    rw [hP', hdiag, Finset.card_product] at hsplit
    rcases Nat.eq_zero_or_pos A.card with hm | hm
    · simp [hm] at hsplit ⊢
      omega
    · have hmul : A.card * A.card = A.card * (A.card - 1) + A.card := by
        obtain ⟨m, hm'⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
        rw [hm', Nat.add_sub_cancel]
        ring
      omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) P := by
    intro p hp q hq h
    simp only [hP, Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq]
      at hp hq
    obtain ⟨⟨hp1, hp2⟩, hpne⟩ := hp
    obtain ⟨⟨hq1, hq2⟩, hqne⟩ := hq
    simp only at h
    obtain ⟨h1, h2⟩ := hdist p.1 hp1 p.2 hp2 q.1 hq1 q.2 hq2 hpne hqne h
    exact Prod.ext h1 h2
  have hsub : P.image (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
      ⊆ (Finset.Icc (-(n : ℤ)) n).erase 0 := by
    intro z hz
    simp only [Finset.mem_image] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    simp only [hP, Finset.mem_filter, Finset.mem_product] at hp
    have hp1 : p.1 ≤ n := by
      have := hA hp.1.1
      simp only [Finset.mem_range] at this
      omega
    have hp2 : p.2 ≤ n := by
      have := hA hp.1.2
      simp only [Finset.mem_range] at this
      omega
    simp only [Finset.mem_erase, Finset.mem_Icc]
    refine ⟨?_, by omega, by omega⟩
    intro hzero
    apply hp.2
    have : (p.1 : ℤ) = p.2 := by linarith
    exact_mod_cast this
  have h1 : P.card = (P.image (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)).card :=
    (Finset.card_image_of_injOn hinj).symm
  have h2 := Finset.card_le_card hsub
  have hcard : ((Finset.Icc (-(n : ℤ)) n).erase 0).card = 2 * n := by
    rw [Finset.card_erase_of_mem (by simp), Int.card_Icc]
    simp
    omega
  omega
