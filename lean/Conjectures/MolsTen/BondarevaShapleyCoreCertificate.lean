import Mathlib

theorem Conjectures.MolsTen.BondarevaShapleyCoreCertificate : ∀ (n : ℕ) (v : Finset (Fin n) → ℝ) (x : Fin n → ℝ) (lam : Finset (Fin n) → ℝ), (∀ S, 0 ≤ lam S) → (∀ i, ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), lam S = 1) → (∀ S, v S ≤ ∑ i ∈ S, x i) → ∑ i, x i = v Finset.univ → ∑ S, lam S * v S ≤ v Finset.univ := by
  intro n v x lam hlam hbal hcore htotal
  have hswap : ∑ S, lam S * (∑ i ∈ S, x i) = ∑ i, x i := by
    have hterm : ∀ S : Finset (Fin n), lam S * (∑ i ∈ S, x i)
        = ∑ i, (if i ∈ S then lam S * x i else 0) := by
      intro S
      have hfilter : Finset.univ.filter (fun i => i ∈ S) = S := by
        ext i
        simp
      calc lam S * (∑ i ∈ S, x i)
          = ∑ i ∈ S, lam S * x i := Finset.mul_sum _ _ _
        _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ S), lam S * x i := by
            rw [hfilter]
        _ = ∑ i, (if i ∈ S then lam S * x i else 0) := Finset.sum_filter _ _
    calc ∑ S, lam S * (∑ i ∈ S, x i)
        = ∑ S, ∑ i, (if i ∈ S then lam S * x i else 0) := by
          apply Finset.sum_congr rfl
          intro S _
          exact hterm S
      _ = ∑ i, ∑ S, (if i ∈ S then lam S * x i else 0) := Finset.sum_comm
      _ = ∑ i, x i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter, ← Finset.sum_mul, hbal i, one_mul]
  calc ∑ S, lam S * v S
      ≤ ∑ S, lam S * (∑ i ∈ S, x i) := by
        apply Finset.sum_le_sum
        intro S _
        exact mul_le_mul_of_nonneg_left (hcore S) (hlam S)
    _ = v Finset.univ := by rw [hswap, htotal]
