import Mathlib



theorem Conjectures.MolsTen.HadamardKroneckerProduct : (∀ (n m : ℕ) (H : Fin n → Fin n → ℤ) (K : Fin m → Fin m → ℤ), (∀ i j, H i j = 1 ∨ H i j = -1) → (∀ i j, K i j = 1 ∨ K i j = -1) → (∀ i i', i ≠ i' → ∑ j, H i j * H i' j = 0) → (∀ i i', i ≠ i' → ∑ j, K i j * K i' j = 0) → (∀ p q : Fin n × Fin m, H p.1 q.1 * K p.2 q.2 = 1 ∨ H p.1 q.1 * K p.2 q.2 = -1) ∧ (∀ p p' : Fin n × Fin m, p ≠ p' → ∑ q : Fin n × Fin m, (H p.1 q.1 * K p.2 q.2) * (H p'.1 q.1 * K p'.2 q.2) = 0)) := by
  intro n m H K h k h' k'
  constructor
  · intro p q
    rcases h p.1 q.1 with a|a <;> rcases k p.2 q.2 with b|b <;> norm_num [a,b]
  intro p q ne
  calc
    _ = (∑ j, H p.1 j*H q.1 j)*(∑ j, K p.2 j*K q.2 j) := by
      rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp
      ring
    _ = 0 := by
      by_cases e : p.1 = q.1
      · rw [k' _ _ (fun a => ne (Prod.ext e a)),mul_zero]
      rw [h' _ _ e,zero_mul]
