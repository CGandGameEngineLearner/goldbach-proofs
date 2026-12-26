import Mathlib

theorem Conjectures.MolsTen.SchurTestOperatorBound : ∀ (m n : ℕ) (K : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) (A B : ℝ), (∀ i j, 0 ≤ K i j) → (∀ i, 0 < p i) → (∀ j, 0 < q j) → (∀ i, ∑ j, K i j * q j ≤ A * p i) → (∀ j, ∑ i, K i j * p i ≤ B * q j) → (∑ i, ∑ j, K i j * |x i| * |y j|) ^ 2 ≤ A * B * (∑ i, (x i) ^ 2) * (∑ j, (y j) ^ 2) := by
  intro m n K p q x y A B hK hp hq hrow hcol
  set U : Fin m → Fin n → ℝ := fun i j => Real.sqrt (K i j * q j / p i) * |x i| with hU
  set V : Fin m → Fin n → ℝ := fun i j => Real.sqrt (K i j * p i / q j) * |y j| with hV
  have hprod : ∀ i j, U i j * V i j = K i j * |x i| * |y j| := by
    intro i j
    have h1 : (0:ℝ) ≤ K i j * q j / p i :=
      div_nonneg (mul_nonneg (hK i j) (hq j).le) (hp i).le
    have hab : (K i j * q j / p i) * (K i j * p i / q j) = (K i j) ^ 2 := by
      have hpne : p i ≠ 0 := (hp i).ne'
      have hqne : q j ≠ 0 := (hq j).ne'
      field_simp
    calc U i j * V i j
        = (Real.sqrt (K i j * q j / p i) * Real.sqrt (K i j * p i / q j))
          * (|x i| * |y j|) := by ring
      _ = K i j * |x i| * |y j| := by
          rw [← Real.sqrt_mul h1, hab, Real.sqrt_sq (hK i j)]
          ring
  have hcauchy : (∑ i, ∑ j, K i j * |x i| * |y j|) ^ 2
      ≤ (∑ i, ∑ j, (U i j) ^ 2) * (∑ i, ∑ j, (V i j) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
      (fun z : Fin m × Fin n => U z.1 z.2) (fun z : Fin m × Fin n => V z.1 z.2)
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at h
    have heq : (∑ i, ∑ j, U i j * V i j) = ∑ i, ∑ j, K i j * |x i| * |y j| := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hprod i j
    rw [heq] at h
    exact h
  have hUbound : ∑ i, ∑ j, (U i j) ^ 2 ≤ A * ∑ i, (x i) ^ 2 := by
    have hterm : ∀ i, ∑ j, (U i j) ^ 2
        = (x i) ^ 2 / p i * ∑ j, K i j * q j := by
      intro i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have h1 : (0:ℝ) ≤ K i j * q j / p i :=
        div_nonneg (mul_nonneg (hK i j) (hq j).le) (hp i).le
      show (Real.sqrt (K i j * q j / p i) * |x i|) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt h1, sq_abs]
      ring
    calc ∑ i, ∑ j, (U i j) ^ 2
        = ∑ i, (x i) ^ 2 / p i * ∑ j, K i j * q j := by
          apply Finset.sum_congr rfl
          intro i _
          exact hterm i
      _ ≤ ∑ i, (x i) ^ 2 / p i * (A * p i) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hrow i)
            (div_nonneg (sq_nonneg _) (hp i).le)
      _ = A * ∑ i, (x i) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hpne : p i ≠ 0 := (hp i).ne'
          field_simp
  have hVbound : ∑ i, ∑ j, (V i j) ^ 2 ≤ B * ∑ j, (y j) ^ 2 := by
    have hterm : ∀ j, ∑ i, (V i j) ^ 2
        = (y j) ^ 2 / q j * ∑ i, K i j * p i := by
      intro j
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h1 : (0:ℝ) ≤ K i j * p i / q j :=
        div_nonneg (mul_nonneg (hK i j) (hp i).le) (hq j).le
      show (Real.sqrt (K i j * p i / q j) * |y j|) ^ 2 = _
      rw [mul_pow, Real.sq_sqrt h1, sq_abs]
      ring
    calc ∑ i, ∑ j, (V i j) ^ 2
        = ∑ j, ∑ i, (V i j) ^ 2 := Finset.sum_comm
      _ = ∑ j, (y j) ^ 2 / q j * ∑ i, K i j * p i := by
          apply Finset.sum_congr rfl
          intro j _
          exact hterm j
      _ ≤ ∑ j, (y j) ^ 2 / q j * (B * q j) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hcol j)
            (div_nonneg (sq_nonneg _) (hq j).le)
      _ = B * ∑ j, (y j) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          have hqne : q j ≠ 0 := (hq j).ne'
          field_simp
  have hUnonneg : (0:ℝ) ≤ ∑ i, ∑ j, (U i j) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact sq_nonneg _
  have hVnonneg : (0:ℝ) ≤ ∑ i, ∑ j, (V i j) ^ 2 := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact sq_nonneg _
  calc (∑ i, ∑ j, K i j * |x i| * |y j|) ^ 2
      ≤ (∑ i, ∑ j, (U i j) ^ 2) * (∑ i, ∑ j, (V i j) ^ 2) := hcauchy
    _ ≤ (A * ∑ i, (x i) ^ 2) * (B * ∑ j, (y j) ^ 2) :=
        mul_le_mul hUbound hVbound hVnonneg (le_trans hUnonneg hUbound)
    _ = A * B * (∑ i, (x i) ^ 2) * (∑ j, (y j) ^ 2) := by ring
