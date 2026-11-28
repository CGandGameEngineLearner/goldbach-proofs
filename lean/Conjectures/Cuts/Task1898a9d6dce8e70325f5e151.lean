import Mathlib

theorem Conjectures.Cuts.Task1898a9d6dce8e70325f5e151 :
    ∀ (x1 : Polynomial ℤ), (3 : ℕ) ≤ x1.natDegree → x1.natDegree ≠ (3 : ℕ) →
      ∀ (x4 : ℝ), (0 : ℝ) < x4 → ∃ (x6 : ℝ), (0 : ℝ) < x6 ∧
        ∀ (x7 : ℕ), (2 : ℕ) ≤ x7 → x7 ≤ (2 : ℕ) →
          ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7,
            have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10
            have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) =>
              ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1
            ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ) := by
  classical
  intro P _ _ ε hε
  refine ⟨64, by norm_num, ?_⟩
  intro M hMlo hMhi A hA
  have hM : M = 2 := Nat.le_antisymm hMhi hMlo
  subst M
  let S : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ : Fin 3 => A
  let f : (Fin 3 → ℕ) → ℤ := fun x => ∑ i : Fin 3, Polynomial.eval (x i : ℤ) P
  change (({x ∈ S.product S | f x.1 = f x.2 ∧
    ∀ σ : Equiv.Perm (Fin 3), x.2 ≠ x.1 ∘ ⇑σ}.card : ℕ) : ℝ) ≤
      64 * (2 : ℝ) ^ ε * (A.card : ℝ) ^ 3
  have hAcard : A.card ≤ 2 := by
    have h := Finset.card_le_card hA
    simpa using h
  have hScard : S.card = A.card ^ 3 := by
    simp [S, Fintype.card_fun]
  have hcard : {x ∈ S.product S | f x.1 = f x.2 ∧
      ∀ σ : Equiv.Perm (Fin 3), x.2 ≠ x.1 ∘ ⇑σ}.card ≤ A.card ^ 6 := by
    calc
      _ ≤ (S.product S).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = A.card ^ 6 := by simp [Finset.card_product, hScard]; ring
  have hnat : A.card ^ 6 ≤ 64 * A.card ^ 3 := by
    interval_cases A.card <;> norm_num
  have hreal : (A.card : ℝ) ^ 6 ≤ 64 * (A.card : ℝ) ^ 3 := by
    exact_mod_cast hnat
  have hcard_real : (({x ∈ S.product S | f x.1 = f x.2 ∧
      ∀ σ : Equiv.Perm (Fin 3), x.2 ≠ x.1 ∘ ⇑σ}.card : ℕ) : ℝ) ≤
        (A.card : ℝ) ^ 6 := by
    exact_mod_cast hcard
  calc
    _ ≤ (A.card : ℝ) ^ 6 := hcard_real
    _ ≤ 64 * (A.card : ℝ) ^ 3 := hreal
    _ = 64 * 1 * (A.card : ℝ) ^ 3 := by ring
    _ ≤ 64 * (2 : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
      gcongr
      exact Real.one_le_rpow (by norm_num) hε.le
