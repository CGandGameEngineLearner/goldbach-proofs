import Mathlib

theorem Conjectures.Cuts.Taskae7a5b7dddff26254bdba47d :
    ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) → ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧ ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 < (4 : ℕ) → (2 : ℕ) + (1 : ℕ) ≤ x7 → ∀ x11 ⊆ Finset.Icc (1 : ℕ) x7, have x13 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x13 : Fin (3 : ℕ)) => x11; have x14 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x14 : Fin (3 : ℕ) → ℕ) => ∑ x15 : Fin (3 : ℕ), Polynomial.eval (↑(x14 x15)) x1; ↑{x15 ∈ x13.product x13 | x14 x15.1 = x14 x15.2 ∧ ∀ (x16 : Equiv.Perm (Fin (3 : ℕ))), x15.2 ≠ x15.1 ∘ ⇑x16}.card ≤ x6 * ↑x7 ^ x4 * ↑x11.card ^ (3 : ℕ) := by
  intro P _ _ ε hε
  refine ⟨27, by norm_num, ?_⟩
  intro M _ hM4 hM3 A hA x13 x14
  have hM : M = 3 := by omega
  subst hM
  have hcardA : A.card ≤ 3 := by
    calc A.card ≤ (Finset.Icc 1 3).card := Finset.card_le_card hA
      _ = 3 := by simp
  have hx13 : x13.card = A.card ^ 3 := by
    show (Fintype.piFinset fun _ : Fin 3 => A).card = A.card ^ 3
    simp [Fintype.card_piFinset]
  have key : (x13.product x13).card ≤ 27 * A.card ^ 3 := by
    have hp : (x13.product x13).card = x13.card * x13.card := Finset.card_product x13 x13
    have h27 : A.card ^ 3 ≤ 27 := by
      calc A.card ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left hcardA 3
        _ = 27 := by norm_num
    rw [hp, hx13]
    exact Nat.mul_le_mul_right _ h27
  have h2 : (1 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ ε := Real.one_le_rpow (by norm_num) hε.le
  have ha : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := by positivity
  refine le_trans (b := ((x13.product x13).card : ℝ)) ?_ ?_
  · exact_mod_cast Finset.card_filter_le _ _
  · calc ((x13.product x13).card : ℝ) ≤ ((27 * A.card ^ 3 : ℕ) : ℝ) := by exact_mod_cast key
      _ = 27 * (A.card : ℝ) ^ 3 := by norm_num
      _ ≤ 27 * ((3 : ℕ) : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
          nlinarith [mul_nonneg (sub_nonneg.2 h2) ha]
