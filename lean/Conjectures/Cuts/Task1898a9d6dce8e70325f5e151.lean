import Mathlib
theorem Conjectures.Cuts.Task1898a9d6dce8e70325f5e151 : ∀ (x1 : Polynomial ℤ),   (3 : ℕ) ≤ x1.natDegree →     x1.natDegree ≠ (3 : ℕ) →       ∀ (x4 : ℝ),         (0 : ℝ) < x4 →           ∃ (x6 : ℝ),             (0 : ℝ) < x6 ∧               ∀ (x7 : ℕ),                 (2 : ℕ) ≤ x7 →                   x7 ≤ (2 : ℕ) →                     ∀ x10 ⊆ Finset.Icc (1 : ℕ) x7,                       have x12 : Finset (Fin (3 : ℕ) → ℕ) := Fintype.piFinset fun (x12 : Fin (3 : ℕ)) => x10;                       have x13 : (Fin (3 : ℕ) → ℕ) → ℤ := fun (x13 : Fin (3 : ℕ) → ℕ) => ∑ x14 : Fin (3 : ℕ), Polynomial.eval (↑(x13 x14)) x1;                       ↑{x14 ∈ x12.product x12 | x13 x14.1 = x13 x14.2 ∧ ∀ (x15 : Equiv.Perm (Fin (3 : ℕ))), x14.2 ≠ x14.1 ∘ ⇑x15}.card ≤ x6 * ↑x7 ^ x4 * ↑x10.card ^ (3 : ℕ) := by
  classical
  intro P _ _ ε hε
  refine ⟨64,by norm_num,?_⟩
  intro M hM hM' A hA
  have hM2 : M=2 := by omega
  subst M
  intro T value
  have ht : T.card = A.card^3 := by simp [T]
  have hc := Finset.card_le_card hA
  have hA2 : A.card ≤ 2 := by simpa using hc
  have hf := Finset.card_filter_le (T.product T)
    (fun z => value z.1 = value z.2 ∧ ∀ σ : Equiv.Perm (Fin 3), z.2 ≠ z.1 ∘ σ)
  have htprod : (T.product T).card = A.card^3*A.card^3 :=
    (Finset.card_product T T).trans (by rw [ht])
  have hg := hf.trans_eq htprod
  have hReal : (1:ℝ) ≤ (2:ℝ)^ε := Real.one_le_rpow (by norm_num) hε.le
  apply (Nat.cast_le.mpr hg).trans
  push_cast
  rcases (show A.card=0 ∨ A.card=1 ∨ A.card=2 by omega) with h|h|h
  all_goals rw [h]; norm_num <;> linarith
