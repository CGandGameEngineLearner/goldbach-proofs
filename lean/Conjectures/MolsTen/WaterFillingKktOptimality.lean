import Mathlib

theorem Conjectures.MolsTen.WaterFillingKktOptimality : ∀ (n : ℕ) (a x y : Fin n → ℝ) (lam : ℝ), (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) → ∑ i, x i = ∑ i, y i → (∀ i, x i = 0 → a i ≤ lam) → (∀ i, 0 < x i → a i - x i = lam) → ∑ i, (a i * y i - y i ^ 2 / 2) ≤ ∑ i, (a i * x i - x i ^ 2 / 2) := by
  intro n a x y lam hx hy hsum hzero hpos
  have hpoint : ∀ i, (a i * y i - y i ^ 2 / 2) - (a i * x i - x i ^ 2 / 2)
      ≤ lam * (y i - x i) := by
    intro i
    rcases (hx i).eq_or_lt with h | h
    · have hx0 : x i = 0 := h.symm
      have hai := hzero i hx0
      nlinarith [sq_nonneg (y i), mul_le_mul_of_nonneg_right hai (hy i)]
    · have hai := hpos i h
      nlinarith [sq_nonneg (y i - x i)]
  have htot : ∑ i, ((a i * y i - y i ^ 2 / 2) - (a i * x i - x i ^ 2 / 2))
      ≤ ∑ i, lam * (y i - x i) :=
    Finset.sum_le_sum fun i _ => hpoint i
  have eL : ∑ i, ((a i * y i - y i ^ 2 / 2) - (a i * x i - x i ^ 2 / 2))
      = (∑ i, (a i * y i - y i ^ 2 / 2)) - ∑ i, (a i * x i - x i ^ 2 / 2) :=
    Finset.sum_sub_distrib _ _
  have eR : ∑ i, lam * (y i - x i) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hsum, sub_self, mul_zero]
  rw [eL, eR] at htot
  linarith
