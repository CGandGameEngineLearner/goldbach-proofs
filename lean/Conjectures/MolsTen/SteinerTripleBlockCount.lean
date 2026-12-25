import Mathlib

theorem Conjectures.MolsTen.SteinerTripleBlockCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (B : Finset (Finset α)), (∀ b ∈ B, b.card = 3) → (∀ x y : α, x ≠ y → (B.filter (fun b => x ∈ b ∧ y ∈ b)).card = 1) → 6 * B.card = Fintype.card α * (Fintype.card α - 1) := by
  intro α _ _ B hB hpair
  classical
  have hdiag : ∀ s : Finset α, ((s ×ˢ s).filter (fun p => p.1 ≠ p.2)).card
      = s.card * (s.card - 1) := by
    intro s
    have hd : ((s ×ˢ s).filter (fun p => p.1 = p.2)).card = s.card := by
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact hp.1.1
      · intro p hp q hq h
        simp only [Finset.mem_filter, Finset.mem_product] at hp hq
        exact Prod.ext h (by rw [← hp.2, ← hq.2, h])
      · intro a ha
        exact ⟨(a, a), by simp [ha], rfl⟩
    have hsplit : ((s ×ˢ s).filter (fun p => p.1 = p.2)).card
        + ((s ×ˢ s).filter (fun p => ¬p.1 = p.2)).card
        = (s ×ˢ s).card :=
      Finset.card_filter_add_card_filter_not _
    have hP' : (s ×ˢ s).filter (fun p => ¬p.1 = p.2)
        = (s ×ˢ s).filter (fun p => p.1 ≠ p.2) := rfl
    rw [hP', hd, Finset.card_product] at hsplit
    rcases Nat.eq_zero_or_pos s.card with hm | hm
    · simp [hm] at hsplit ⊢
      omega
    · have hmul : s.card * s.card = s.card * (s.card - 1) + s.card := by
        obtain ⟨m, hm'⟩ : ∃ m, s.card = m + 1 := ⟨s.card - 1, by omega⟩
        rw [hm', Nat.add_sub_cancel]
        ring
      omega
  have hleft : (B.sigma (fun b =>
      (b ×ˢ b).filter (fun p => p.1 ≠ p.2))).card = B.card * 6 := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => 6) ?_]
    · simp [Finset.sum_const, nsmul_eq_mul]
    · intro b hb
      rw [hdiag b, hB b hb]
  set P := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : α × α => p.1 ≠ p.2) with hP
  have hright : (P.sigma (fun p =>
      B.filter (fun b => p.1 ∈ b ∧ p.2 ∈ b))).card
      = Fintype.card α * (Fintype.card α - 1) := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [hP, hdiag, Finset.card_univ]
    · intro p hp
      simp only [hP, Finset.mem_filter] at hp
      exact hpair p.1 p.2 hp.2
  have hbij : (B.sigma (fun b =>
        (b ×ˢ b).filter (fun p => p.1 ≠ p.2))).card
      = (P.sigma (fun p =>
        B.filter (fun b => p.1 ∈ b ∧ p.2 ∈ b))).card := by
    apply Finset.card_nbij' (fun q => (⟨q.2, q.1⟩ : Σ _ : α × α, Finset α))
      (fun q => (⟨q.2, q.1⟩ : Σ _ : Finset α, α × α))
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq2
      apply Finset.mem_sigma.mpr
      constructor
      · simp only [hP, Finset.mem_filter, Finset.mem_product,
          Finset.mem_univ, true_and]
        exact hq2.2
      · simp only [Finset.mem_filter]
        exact ⟨hq1, hq2.1.1, hq2.1.2⟩
    · intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_sigma.mp hq
      simp only [Finset.mem_filter] at hq2
      simp only [hP, Finset.mem_filter] at hq1
      apply Finset.mem_sigma.mpr
      constructor
      · exact hq2.1
      · simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hq2.2.1, hq2.2.2⟩, hq1.2⟩
    · intro q _
      cases q with
      | mk b p => rfl
    · intro q _
      cases q with
      | mk p b => rfl
  rw [hleft, hright] at hbij
  omega
