import Mathlib

/-!
# Pole multiplicity of a finite Euler product

Manuscript: EDGE-Public, `papers/function-field-ramanujan-and-reciprocity`,
Volume 4 (temperedness), section C4.

The finite Euler polynomial is `∏ i, (1 - C (a i) * X)` over `ℂ`.
Its root multiplicity at `1` counts exactly the factors whose weight `a i`
equals `1` (zero weights and repeated factors are allowed): such a factor
contributes multiplicity `1`, every other factor is nonvanishing at `1`
and contributes `0`.
-/

theorem Conjectures.Langlands.PoleMultiplicity : (by
  classical
  exact ∀ (n : ℕ) (a : Fin n → ℂ), Polynomial.rootMultiplicity 1 (∏ i, (1 - Polynomial.C (a i)*Polynomial.X : Polynomial ℂ)) = (Finset.univ.filter fun i => a i = 1).card) := by
  classical
  intro n a
  -- Each factor is nonzero (it evaluates to `1` at `X = 0`).
  have hfne : ∀ i : Fin n, (1 - Polynomial.C (a i) * Polynomial.X : Polynomial ℂ) ≠ 0 := by
    intro i h
    have h0 := congrArg (fun p : Polynomial ℂ => p.eval 0) h
    simp at h0
  -- Single-factor multiplicity.
  have hsingle : ∀ i : Fin n,
      (1 - Polynomial.C (a i) * Polynomial.X : Polynomial ℂ).rootMultiplicity 1
        = if a i = 1 then 1 else 0 := by
    intro i
    by_cases h : a i = 1
    · have heq : (1 - Polynomial.C (a i) * Polynomial.X : Polynomial ℂ)
          = Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) := by
        rw [h]; simp
      rw [heq, Polynomial.rootMultiplicity_C_mul (by norm_num : (-1 : ℂ) ≠ 0)]
      have h1 : (if a i = 1 then (1 : ℕ) else 0) = 1 := by simp [h]
      rw [h1]
      simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (1 : ℂ))
    · have hroot : ¬ (1 - Polynomial.C (a i) * Polynomial.X : Polynomial ℂ).IsRoot 1 := by
        simp [Polynomial.IsRoot, sub_eq_zero]
        exact Ne.symm h
      rw [Polynomial.rootMultiplicity_eq_zero hroot]
      simp [h]
  -- Multiplicativity over the finite product.
  have hprod : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (1 - Polynomial.C (a i) * Polynomial.X : Polynomial ℂ)).rootMultiplicity 1
        = ∑ i ∈ s, (if a i = 1 then 1 else 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have hne : (∏ i ∈ s, (1 - Polynomial.C (a i) * Polynomial.X : Polynomial ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _ => hfne i)
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        Polynomial.rootMultiplicity_mul (mul_ne_zero (hfne j) hne), ih, hsingle j]
  rw [hprod Finset.univ, Finset.card_filter]
