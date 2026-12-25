import Mathlib

theorem Conjectures.MolsTen.ProjectivePlanePointCount : ∀ (α : Type) [Fintype α] [DecidableEq α] (L : Finset (Finset α)) (q : ℕ) (x : α), (∀ l ∈ L, l.card = q + 1) → (∀ y : α, y ≠ x → (L.filter (fun l => x ∈ l ∧ y ∈ l)).card = 1) → (L.filter (fun l => x ∈ l)).card = q + 1 → Fintype.card α = q * q + q + 1 := by
  intro α _ _ L q x hline hpair hthrough
  classical
  have hleft : ((L.filter (fun l => x ∈ l)).sigma
      (fun l => l.erase x)).card = (q + 1) * q := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => q) ?_]
    · simp [Finset.sum_const, nsmul_eq_mul, hthrough]
    · intro l hl
      simp only [Finset.mem_filter] at hl
      rw [Finset.card_erase_of_mem hl.2, hline l hl.1]
      omega
  have hright : ((Finset.univ.erase x).sigma
      (fun y => L.filter (fun l => x ∈ l ∧ y ∈ l))).card
      = Fintype.card α - 1 := by
    rw [Finset.card_sigma]
    rw [Finset.sum_congr rfl (g := fun _ => 1) ?_]
    · simp [Finset.card_erase_of_mem (Finset.mem_univ x)]
    · intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
      exact hpair y hy
  have hbij : ((L.filter (fun l => x ∈ l)).sigma
        (fun l => l.erase x)).card
      = ((Finset.univ.erase x).sigma
        (fun y => L.filter (fun l => x ∈ l ∧ y ∈ l))).card := by
    apply Finset.card_nbij' (fun q => (⟨q.2, q.1⟩ : Σ _ : α, Finset α))
      (fun q => (⟨q.2, q.1⟩ : Σ _ : Finset α, α))
    · intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_sigma.mp hs
      simp only [Finset.mem_filter] at hs1
      simp only [Finset.mem_erase] at hs2
      apply Finset.mem_sigma.mpr
      constructor
      · simp [hs2.1]
      · simp only [Finset.mem_filter]
        exact ⟨hs1.1, hs1.2, hs2.2⟩
    · intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_sigma.mp hs
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs1
      simp only [Finset.mem_filter] at hs2
      apply Finset.mem_sigma.mpr
      constructor
      · simp only [Finset.mem_filter]
        exact ⟨hs2.1, hs2.2.1⟩
      · simp only [Finset.mem_erase]
        exact ⟨hs1, hs2.2.2⟩
    · intro s _
      cases s with
      | mk l y => rfl
    · intro s _
      cases s with
      | mk y l => rfl
  rw [hleft, hright] at hbij
  have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  have hmul : (q + 1) * q = q * q + q := by ring
  omega
