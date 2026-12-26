import Mathlib

theorem Conjectures.MolsTen.LassoKktOptimalityCertificate : ∀ (n m : ℕ) (X : Fin m → Fin n → ℝ) (y : Fin m → ℝ) (b b' s : Fin n → ℝ) (lam : ℝ), 0 ≤ lam → (∀ j, |s j| ≤ 1) → (∀ j, s j * b j = |b j|) → (∀ j, ∑ i, X i j * (y i - ∑ k, X i k * b k) = lam * s j) → (1 / 2) * ∑ i, (y i - ∑ k, X i k * b k) ^ 2 + lam * ∑ j, |b j| ≤ (1 / 2) * ∑ i, (y i - ∑ k, X i k * b' k) ^ 2 + lam * ∑ j, |b' j| := by
  intro n m X y b b' s lam hlam hs hsb hkkt
  set r := fun i => y i - ∑ k, X i k * b k with hr
  set d := fun j => b' j - b j with hd
  have hres : ∀ i, y i - ∑ k, X i k * b' k
      = r i - ∑ k, X i k * d k := by
    intro i
    have hsum : ∑ k, X i k * b' k
        = (∑ k, X i k * b k) + ∑ k, X i k * d k := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hd]
      ring
    rw [hsum]
    simp only [hr]
    ring
  have hrkkt : ∀ j, ∑ i, X i j * r i = lam * s j := hkkt
  have hcross : ∑ i, r i * (∑ j, X i j * d j)
      = lam * ∑ j, s j * d j := by
    calc ∑ i, r i * (∑ j, X i j * d j)
        = ∑ i, ∑ j, d j * (X i j * r i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = ∑ j, ∑ i, d j * (X i j * r i) := Finset.sum_comm
      _ = ∑ j, d j * (lam * s j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum, hrkkt j]
      _ = lam * ∑ j, s j * d j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
  have hexp : ∑ i, (y i - ∑ k, X i k * b' k) ^ 2
      = ∑ i, (r i) ^ 2 - 2 * (lam * ∑ j, s j * d j)
        + ∑ i, (∑ j, X i j * d j) ^ 2 := by
    calc ∑ i, (y i - ∑ k, X i k * b' k) ^ 2
        = ∑ i, (r i - ∑ j, X i j * d j) ^ 2 :=
          Finset.sum_congr rfl fun i _ => by rw [hres i]
      _ = ∑ i, ((r i) ^ 2 - 2 * (r i * (∑ j, X i j * d j))
            + (∑ j, X i j * d j) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, (r i) ^ 2 - 2 * (lam * ∑ j, s j * d j)
            + ∑ i, (∑ j, X i j * d j) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hcross]
  have hl1 : ∑ j, |b j| + ∑ j, s j * d j ≤ ∑ j, |b' j| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have h1 : s j * b' j ≤ |b' j| := by
      calc s j * b' j ≤ |s j * b' j| := le_abs_self _
        _ = |s j| * |b' j| := abs_mul _ _
        _ ≤ 1 * |b' j| :=
            mul_le_mul_of_nonneg_right (hs j) (abs_nonneg _)
        _ = |b' j| := one_mul _
    have h2 := hsb j
    have h3 : s j * d j = s j * b' j - s j * b j := by
      simp only [hd]
      ring
    rw [h3]
    linarith
  have hnn : 0 ≤ ∑ i, (∑ j, X i j * d j) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hlaml1 := mul_le_mul_of_nonneg_left hl1 hlam
  rw [mul_add] at hlaml1
  show (1 / 2) * ∑ i, (r i) ^ 2 + lam * ∑ j, |b j|
      ≤ (1 / 2) * ∑ i, (y i - ∑ k, X i k * b' k) ^ 2
        + lam * ∑ j, |b' j|
  rw [hexp]
  linarith
