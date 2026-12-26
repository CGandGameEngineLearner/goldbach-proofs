import Mathlib

theorem Conjectures.MolsTen.CuckooHashingMaxLoadCountingBound : ∀ (n : ℕ) (d : Fin n → ℕ), 0 < n → ∃ i, (∀ j, d j ≤ d i) ∧ ∑ j, d j ≤ n * d i := by
  intro n d hn
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ d
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i, fun j => hi j (Finset.mem_univ j), ?_⟩
  calc ∑ j, d j ≤ ∑ _j : Fin n, d i :=
        Finset.sum_le_sum fun j _ => hi j (Finset.mem_univ j)
    _ = n * d i := by simp
