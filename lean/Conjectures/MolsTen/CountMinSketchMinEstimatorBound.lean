import Mathlib

theorem Conjectures.MolsTen.CountMinSketchMinEstimatorBound : ∀ (n : ℕ) (e : Fin n → ℝ), 0 < n → ∃ i, e i ≤ (∑ j, e j) / (n : ℝ) := by
  intro n e hn
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ e
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  have hsum : (n : ℝ) * e i ≤ ∑ j, e j := by
    calc (n : ℝ) * e i = ∑ _j : Fin n, e i := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ∑ j, e j :=
          Finset.sum_le_sum fun j _ => hi j (Finset.mem_univ j)
  rw [le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ))]
  have hcomm : e i * (n : ℝ) = (n : ℝ) * e i := mul_comm _ _
  linarith
