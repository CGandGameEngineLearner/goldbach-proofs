import Mathlib

theorem Conjectures.MolsTen.AffinePlaneLineCount : ∀ (P : Type) [Fintype P] [DecidableEq P] (lines : Finset (Finset P)) (n : ℕ), 0 < n → Fintype.card P = n ^ 2 → (∀ l ∈ lines, l.card = n) → (∀ p : P, (lines.filter (fun l => p ∈ l)).card = n + 1) → lines.card = n ^ 2 + n := by
  intro P _ _ lines n hn hpoints hline hdeg
  classical
  have hinc : ∑ l ∈ lines, l.card
      = ∑ p : P, (lines.filter (fun l => p ∈ l)).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := lines) (t := (Finset.univ : Finset P))
      (r := fun l p => p ∈ l)
    calc ∑ l ∈ lines, l.card
        = ∑ l ∈ lines, (Finset.bipartiteAbove (fun l p => p ∈ l)
            Finset.univ l).card := by
          apply Finset.sum_congr rfl
          intro l _
          simp [Finset.bipartiteAbove]
      _ = ∑ p : P, (Finset.bipartiteBelow (fun l p => p ∈ l) lines p).card := h
      _ = ∑ p : P, (lines.filter (fun l => p ∈ l)).card := by
          apply Finset.sum_congr rfl
          intro p _
          rfl
  rw [Finset.sum_congr rfl (fun l hl => hline l hl), Finset.sum_const,
    smul_eq_mul] at hinc
  rw [Finset.sum_congr rfl (fun p _ => hdeg p), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, hpoints] at hinc
  have hmul : lines.card * n = (n ^ 2 + n) * n := by
    rw [hinc]
    ring
  exact Nat.eq_of_mul_eq_mul_right hn hmul
