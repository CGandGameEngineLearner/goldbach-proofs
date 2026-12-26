import Mathlib

theorem Conjectures.MolsTen.JohnsonAveragingBound : ∀ (n : ℕ) (C : Finset (Fin n → Bool)) (w : ℕ), 0 < n → (∀ c ∈ C, (Finset.univ.filter (fun i => c i = true)).card = w) → ∃ i : Fin n, C.card * w ≤ n * (C.filter (fun c => c i = true)).card := by
  intro n C w hn hw
  classical
  have hdouble : (∑ i : Fin n, (C.filter (fun c => c i = true)).card)
      = C.card * w := by
    have hexpand : ∀ i : Fin n,
        (C.filter (fun c => c i = true)).card
          = ∑ c ∈ C, (if c i = true then 1 else 0) := by
      intro i
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl (fun i _ => hexpand i), Finset.sum_comm]
    have hterm : ∀ c ∈ C,
        (∑ i : Fin n, (if c i = true then 1 else 0)) = w := by
      intro c hc
      rw [← Finset.card_filter, hw c hc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  by_contra hcon
  push_neg at hcon
  have hsum_lt : (∑ i : Fin n, n * (C.filter (fun c => c i = true)).card)
      < ∑ _i : Fin n, C.card * w :=
    Finset.sum_lt_sum (fun i _ => le_of_lt (hcon i))
      ⟨⟨0, hn⟩, Finset.mem_univ _, hcon ⟨0, hn⟩⟩
  rw [← Finset.mul_sum, hdouble, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum_lt
  exact lt_irrefl _ hsum_lt
