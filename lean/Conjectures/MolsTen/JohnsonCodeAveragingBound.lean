import Mathlib

theorem Conjectures.MolsTen.JohnsonCodeAveragingBound : ∀ (n w : ℕ) (C : Finset (Fin n → Bool)), 0 < n → (∀ c ∈ C, (Finset.univ.filter (fun i => c i = true)).card = w) → ∃ i, C.card * w ≤ n * (C.filter (fun c => c i = true)).card := by
  intro n w C hn hweight
  have hdouble : C.card * w
      = ∑ i, (C.filter (fun c => c i = true)).card := by
    calc C.card * w
        = ∑ c ∈ C, w := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ c ∈ C, ∑ i, (if c i = true then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro c hc
          rw [← hweight c hc]
          exact (Finset.sum_boole (fun i => c i = true) Finset.univ).symm
      _ = ∑ i, ∑ c ∈ C, (if c i = true then 1 else 0) := Finset.sum_comm
      _ = ∑ i, (C.filter (fun c => c i = true)).card := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_boole _ _
  by_contra hcon
  push_neg at hcon
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∑ i, n * (C.filter (fun c => c i = true)).card
      < ∑ i : Fin n, C.card * w :=
    Finset.sum_lt_sum_of_nonempty hnonempty (fun i _ => hcon i)
  rw [← Finset.mul_sum, ← hdouble] at hlt
  have hsumconst : ∑ i : Fin n, C.card * w = n * (C.card * w) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hsumconst] at hlt
  exact lt_irrefl _ hlt
