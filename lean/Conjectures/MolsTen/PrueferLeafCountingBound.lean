import Mathlib

theorem Conjectures.MolsTen.PrueferLeafCountingBound : ∀ (n : ℕ) (c : Fin n → ℕ), 2 ≤ n → ∑ i, c i = n - 2 → 2 ≤ (Finset.univ.filter (fun i => c i = 0)).card ∧ ∑ i, (1 + c i) = 2 * n - 2 := by
  intro n c hn hsum
  have hdeg : ∑ i, (1 + c i) = 2 * n - 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one, hsum]
    omega
  refine ⟨?_, hdeg⟩
  have hnonzero : (Finset.univ.filter (fun i => ¬ c i = 0)).card
      ≤ ∑ i, c i := by
    calc (Finset.univ.filter (fun i => ¬ c i = 0)).card
        = ∑ _i ∈ Finset.univ.filter (fun i => ¬ c i = 0), 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i => ¬ c i = 0), c i := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : ¬ c i = 0 := (Finset.mem_filter.mp hi).2
          omega
      _ ≤ ∑ i, c i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i _ _ => Nat.zero_le _
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i => c i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  omega
