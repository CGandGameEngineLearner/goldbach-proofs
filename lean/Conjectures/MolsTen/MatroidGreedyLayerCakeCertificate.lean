import Mathlib

theorem Conjectures.MolsTen.MatroidGreedyLayerCakeCertificate : ∀ (n : ℕ) (w : Fin n → ℕ) (B I : Finset (Fin n)), (∀ t : ℕ, (I.filter (fun i => t < w i)).card ≤ (B.filter (fun i => t < w i)).card) → ∑ i ∈ I, w i ≤ ∑ i ∈ B, w i := by
  intro n w B I hthresh
  set M : ℕ := (Finset.univ.sup w) + 1 with hM
  have hw_le : ∀ i, w i ≤ M := by
    intro i
    have h := Finset.le_sup (f := w) (Finset.mem_univ i)
    omega
  have hlayer : ∀ F : Finset (Fin n),
      ∑ i ∈ F, w i = ∑ t ∈ Finset.range M, (F.filter (fun i => t < w i)).card := by
    intro F
    calc ∑ i ∈ F, w i
        = ∑ i ∈ F, ∑ t ∈ Finset.range M, (if t < w i then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          have hfilter : (Finset.range M).filter (fun t => t < w i)
              = Finset.range (w i) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · intro h
              exact h.2
            · intro h
              exact ⟨lt_of_lt_of_le h (hw_le i), h⟩
          simp only [Finset.sum_boole, hfilter, Finset.card_range, Nat.cast_id]
      _ = ∑ t ∈ Finset.range M, ∑ i ∈ F, (if t < w i then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ t ∈ Finset.range M, (F.filter (fun i => t < w i)).card := by
          apply Finset.sum_congr rfl
          intro t _
          exact Finset.sum_boole _ _
  rw [hlayer I, hlayer B]
  exact Finset.sum_le_sum fun t _ => hthresh t
