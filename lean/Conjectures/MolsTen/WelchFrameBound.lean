import Mathlib

theorem Conjectures.MolsTen.WelchFrameBound : ∀ (n m : ℕ) (x : Fin m → Fin n → ℝ), (∀ i : Fin m, ∑ t : Fin n, x i t ^ 2 = 1) → (m : ℝ) ^ 2 / (n : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin m, (∑ t : Fin n, x i t * x j t) ^ 2 := by
  intro n m x hx
  classical
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.cast_zero, div_zero]
    exact Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set A : Fin n → Fin n → ℝ := fun t s => ∑ i : Fin m, x i t * x i s with hA
  have hRHS : ∑ i : Fin m, ∑ j : Fin m, (∑ t : Fin n, x i t * x j t) ^ 2
      = ∑ t : Fin n, ∑ s : Fin n, A t s ^ 2 := by
    have step1 : ∀ i j : Fin m, (∑ t : Fin n, x i t * x j t) ^ 2
        = ∑ t : Fin n, ∑ s : Fin n,
          (x i t * x i s) * (x j t * x j s) := by
      intro i j
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => step1 i j))]
    calc ∑ i : Fin m, ∑ j : Fin m, ∑ t : Fin n, ∑ s : Fin n,
          (x i t * x i s) * (x j t * x j s)
        = ∑ i : Fin m, ∑ t : Fin n, ∑ j : Fin m, ∑ s : Fin n,
          (x i t * x i s) * (x j t * x j s) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ t : Fin n, ∑ i : Fin m, ∑ j : Fin m, ∑ s : Fin n,
          (x i t * x i s) * (x j t * x j s) := Finset.sum_comm
      _ = ∑ t : Fin n, ∑ i : Fin m, ∑ s : Fin n, ∑ j : Fin m,
          (x i t * x i s) * (x j t * x j s) := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
      _ = ∑ t : Fin n, ∑ s : Fin n, ∑ i : Fin m, ∑ j : Fin m,
          (x i t * x i s) * (x j t * x j s) := by
          apply Finset.sum_congr rfl
          intro t _
          exact Finset.sum_comm
      _ = ∑ t : Fin n, ∑ s : Fin n, A t s ^ 2 := by
          apply Finset.sum_congr rfl
          intro t _
          apply Finset.sum_congr rfl
          intro s _
          rw [sq, hA, Finset.sum_mul_sum]
  have hdiag : ∑ t : Fin n, A t t ^ 2
      ≤ ∑ t : Fin n, ∑ s : Fin n, A t s ^ 2 := by
    apply Finset.sum_le_sum
    intro t _
    exact Finset.single_le_sum (fun s _ => sq_nonneg (A t s))
      (Finset.mem_univ t)
  have htrace : ∑ t : Fin n, A t t = m := by
    rw [Finset.sum_comm]
    simp only [hA, ← sq]
    rw [Finset.sum_congr rfl (fun i _ => hx i)]
    simp
  have hcauchy : (m : ℝ) ^ 2 ≤ n * ∑ t : Fin n, A t t ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun t => A t t)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    rw [htrace] at h
    exact h
  rw [hRHS]
  have hle : (m : ℝ) ^ 2 / n ≤ ∑ t : Fin n, A t t ^ 2 := by
    rw [div_le_iff₀ hn']
    calc (m : ℝ) ^ 2 ≤ n * ∑ t : Fin n, A t t ^ 2 := hcauchy
      _ = (∑ t : Fin n, A t t ^ 2) * n := by ring
  exact le_trans hle hdiag
