import Mathlib

theorem Conjectures.MolsTen.IncidencePointLineCountingBound : ∀ (p l : ℕ) (a : Fin p → Fin l → ℝ), (∀ i j, a i j = 0 ∨ a i j = 1) → (∀ j k, j ≠ k → ∑ i, a i j * a i k ≤ 1) → (∑ i, ∑ j, a i j) ^ 2 ≤ (p : ℝ) * ((∑ i, ∑ j, a i j) + (l : ℝ) ^ 2 - (l : ℝ)) := by
  intro p l a ha hpair
  set I := ∑ i, ∑ j, a i j with hI
  have hsq : ∀ i j, a i j * a i j = a i j := by
    intro i j
    rcases ha i j with h | h <;> rw [h] <;> norm_num
  have hdiag : ∀ j, ∑ i, a i j * a i j = ∑ i, a i j :=
    fun j => Finset.sum_congr rfl fun i _ => hsq i j
  have hrowsq : ∑ i, (∑ j, a i j) ^ 2 = ∑ j, ∑ k, ∑ i, a i j * a i k := by
    calc ∑ i, (∑ j, a i j) ^ 2
        = ∑ i, ∑ j, ∑ k, a i j * a i k := by
          apply Finset.sum_congr rfl
          intro i _
          rw [sq, Finset.sum_mul_sum]
      _ = ∑ j, ∑ i, ∑ k, a i j * a i k := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, a i j * a i k := by
          apply Finset.sum_congr rfl
          intro j _
          exact Finset.sum_comm
  have hterm : ∀ j, ∑ k, ∑ i, a i j * a i k
      ≤ (∑ i, a i j) + ((l - 1 : ℕ) : ℝ) := by
    intro j
    have hsplit : ∑ k, ∑ i, a i j * a i k
        = (∑ i, a i j * a i j)
          + ∑ k ∈ Finset.univ.erase j, ∑ i, a i j * a i k :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
    rw [hsplit, hdiag j]
    have hoff : ∑ k ∈ Finset.univ.erase j, ∑ i, a i j * a i k
        ≤ ((l - 1 : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.univ.erase j, ∑ i, a i j * a i k
          ≤ ∑ _k ∈ Finset.univ.erase j, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro k hk
            exact hpair j k (Ne.symm (Finset.mem_erase.mp hk).1)
        _ = ((l - 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  have hsumterm : ∑ j, ∑ k, ∑ i, a i j * a i k
      ≤ ∑ j, ((∑ i, a i j) + ((l - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun j _ => hterm j
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsumterm
  have hIeq : (∑ j, ∑ i, a i j) = I := Finset.sum_comm
  have hcast : (l : ℝ) * ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) ^ 2 - (l : ℝ) := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h
      norm_num
    · have h1 : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
        rw [Nat.cast_sub h]
        norm_num
      rw [h1]
      have h2 : (l : ℝ) * ((l : ℝ) - 1) = (l : ℝ) ^ 2 - (l : ℝ) := by ring
      rw [h2]
  have hbound : ∑ j, ∑ k, ∑ i, a i j * a i k
      ≤ I + ((l : ℝ) ^ 2 - (l : ℝ)) := by linarith [hIeq]
  have hcauchy : I ^ 2 ≤ (p : ℝ) * ∑ i, (∑ j, a i j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin p => (1 : ℝ)) (fun i => ∑ j, a i j)
    simpa [hI] using h
  calc I ^ 2 ≤ (p : ℝ) * ∑ i, (∑ j, a i j) ^ 2 := hcauchy
    _ ≤ (p : ℝ) * (I + ((l : ℝ) ^ 2 - (l : ℝ))) :=
        mul_le_mul_of_nonneg_left (hrowsq ▸ hbound) (Nat.cast_nonneg p)
    _ = (p : ℝ) * (I + (l : ℝ) ^ 2 - (l : ℝ)) := by ring
