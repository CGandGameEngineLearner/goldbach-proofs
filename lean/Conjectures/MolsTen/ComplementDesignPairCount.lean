import Mathlib

theorem Conjectures.MolsTen.ComplementDesignPairCount : ∀ (α : Type) [DecidableEq α] (B : Finset (Finset α)) (x y : α) (r lam : ℕ), x ≠ y → (B.filter (fun b => x ∈ b)).card = r → (B.filter (fun b => y ∈ b)).card = r → (B.filter (fun b => x ∈ b ∧ y ∈ b)).card = lam → (B.filter (fun b => x ∉ b ∧ y ∉ b)).card + (r + r) = B.card + lam := by
  intro α _ B x y r lam _hxy hrx hry hlam
  classical
  set P := B.filter (fun b => x ∈ b) with hP
  set Q := B.filter (fun b => y ∈ b) with hQ
  have hunion : (P ∪ Q).card + lam = r + r := by
    have h := Finset.card_union_add_card_inter P Q
    have hinter : P ∩ Q
        = B.filter (fun b => x ∈ b ∧ y ∈ b) := by
      ext b
      simp only [hP, hQ, Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [hinter, hlam] at h
    rw [hrx, hry] at h
    omega
  have hneither : (B.filter (fun b => x ∉ b ∧ y ∉ b)).card
      + (P ∪ Q).card = B.card := by
    have hsub : P ∪ Q ⊆ B := by
      intro b hb
      simp only [Finset.mem_union, hP, hQ, Finset.mem_filter] at hb
      cases hb with
      | inl h => exact h.1
      | inr h => exact h.1
    have heq : B.filter (fun b => x ∉ b ∧ y ∉ b)
        = B \ (P ∪ Q) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_union, hP, hQ, Finset.mem_filter]
      tauto
    rw [heq]
    have hsd : (B \ (P ∪ Q)).card = B.card - (P ∪ Q).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hle := Finset.card_le_card hsub
    omega
  omega
