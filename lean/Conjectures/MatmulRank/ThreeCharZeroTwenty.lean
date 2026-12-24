import Conjectures.MatmulRank.ThreeCharZeroTwenty.LengthTwenty

open scoped BigOperators

theorem Conjectures.MatmulRank.ThreeCharZeroTwenty : (by
  exact
    let MM : (R : Type) → [CommRing R] → ℕ → ℕ → ℕ → ℕ → Prop :=
      fun R _ n m p r => ∃ (U : Fin r → Fin n → Fin m → R) (V : Fin r → Fin m → Fin p → R) (W : Fin r → Fin n → Fin p → R),
        ∀ (i i' : Fin n) (j j' : Fin m) (k k' : Fin p),
          ∑ q : Fin r, U q i j * V q j' k * W q i' k' = if i = i' ∧ j = j' ∧ k = k' then 1 else 0
    ∀ (F : Type) [Field F] [CharZero F] (r : ℕ), MM F 3 3 3 r → 20 ≤ r) := by
  classical
  dsimp only
  intro F _ _ r hh
  obtain ⟨U,V,W,h⟩ := hh
  let d : MMRank.Coefficients F (Fin 3) (Fin 3) (Fin 3) (Fin r) :=
    { U := U, V := V, W := fun q k i => W q i k }
  have he : d.IsExact := (MMRank.Coefficients.isExact_iff_on_single d).mpr (by
    intro j i k j'
    ext k' i'
    have hval :
        d.evaluate (Matrix.single j i 1) (Matrix.single k j' 1) k' i' =
          (if i = i' ∧ j = j' ∧ k = k' then 1 else 0) := by
      simp only [MMRank.Coefficients.evaluate, Matrix.sum_apply, Matrix.smul_apply]
      change (∑ c : Fin r,
        ((Matrix.trace (Matrix.of (U c) * Matrix.single j i 1)) *
         (Matrix.trace (Matrix.of (V c) * Matrix.single k j' 1))) •
          W c i' k') = _
      simp only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul, smul_eq_mul, Matrix.of_apply]
      exact h i i' j j' k k' 
    rw [hval]
    by_cases hj : j = j'
    · subst j'
      rw [Matrix.single_mul_single_same]
      simp [Matrix.single_apply, and_comm]
    · rw [Matrix.single_mul_single_of_ne (h := Ne.symm hj)]
      simp [hj])
  let alg : MMRank.ExactAlgorithm F (Fin 3) (Fin 3) (Fin 3) (Fin r) :=
    { toCoefficients := d, exact_formula := he }
  simpa using alg.length_bound_twenty rfl rfl rfl
