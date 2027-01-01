import Mathlib
theorem SU.weighted {E : Type} [Field E] {n : ℕ} (O : ValuationSubring E) (ϖ : Eˣ)
    (a : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) E) (c e : E) (hc : c ∈ O) (he : e ∈ O)
    (h : ∀ i j, ((ϖ ^ (a j - a i) : Eˣ) : E) * A i j ∈ O) :
    ∀ i j, ((ϖ ^ (a j - a i) : Eˣ) : E) * (1+A+c•(A*A)) i j ∈ O ∧
      ((ϖ ^ (a j - a i) : Eˣ) : E) * (1-A+e•(A*A)) i j ∈ O := by
  intro i j
  let w := fun i j => ((ϖ ^ (a j - a i) : Eˣ) : E)
  have h1 : w i j * (1 : Matrix (Fin n) (Fin n) E) i j ∈ O := by
    by_cases hij : i = j
    · subst j
      simp [w]
    · simp [Matrix.one_apply, hij]
  have h2 : w i j * (A*A) i j ∈ O := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply O.sum_mem
    intro k _
    have heq : w i j = w i k * w k j := by
      unfold w
      rw [← Units.val_mul, ← zpow_add, show a k - a i + (a j - a k) = a j - a i by omega]
    rw [heq,mul_mul_mul_comm]
    exact O.toSubring.mul_mem (h i k) (h k j)
  change w i j * _ ∈ O ∧ w i j * _ ∈ O
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_add, mul_sub]
  rw [mul_left_comm (w i j) c, mul_left_comm (w i j) e]
  exact ⟨O.toSubring.add_mem (O.toSubring.add_mem h1 (h i j)) (O.toSubring.mul_mem hc h2),
    O.toSubring.add_mem (O.sub_mem h1 (h i j)) (O.toSubring.mul_mem he h2)⟩
