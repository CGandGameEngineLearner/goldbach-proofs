import Mathlib

theorem Conjectures.GeneralizedRamanujan.PairedRowDivisor : (by
  classical
  exact ∀ (R : Type) [CommRing R] (n : ℕ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (d : R), (∀ i j, d ∣ M (.inl i) j-M (.inr i) j) → d^n ∣ M.det) := by
  classical
  intro R _ n M d hd
  let E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks 1 (-1) 0 1
  have hEdet : E.det = 1 := by
    simp [E, Matrix.det_fromBlocks_zero₂₁]
  let A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := E * M
  have hAdet : A.det = M.det := by
    simp [A, Matrix.det_mul, hEdet]
  rw [← hAdet]
  have hrow : ∀ (i : Fin n) (j : Fin n ⊕ Fin n), d ∣ A (.inl i) j := by
    intro i j
    dsimp [A, E]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    have h1 : ∑ k : Fin n, E (Sum.inl i) (Sum.inl k) * M (Sum.inl k) j = M (Sum.inl i) j := by
      simp [E, Matrix.one_apply]
    have h2 : ∑ k : Fin n, E (Sum.inl i) (Sum.inr k) * M (Sum.inr k) j = -M (Sum.inr i) j := by
      simp [E, Matrix.one_apply]
    rw [h1, h2, ← sub_eq_add_neg]
    exact hd i j
  let q : Fin n → (Fin n ⊕ Fin n) → R := fun i j => Classical.choose (hrow i j)
  have hq : ∀ i j, A (.inl i) j = d * q i j := fun i j => Classical.choose_spec (hrow i j)
  let B : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    fun r j => match r with
      | .inl i => q i j
      | .inr i => A (.inr i) j
  let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks (d • (1 : Matrix (Fin n) (Fin n) R)) 0 0 1
  have hAB : A = D * B := by
    ext r j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases r with
    | inl i =>
      simp [D, B, Matrix.one_apply, hq i j]
    | inr i =>
      simp [D, B, Matrix.one_apply]
  rw [hAB, Matrix.det_mul]
  have hDdet : D.det = d ^ n := by
    simp [D, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Fintype.card_fin]
  rw [hDdet]
  exact dvd_mul_right _ _
