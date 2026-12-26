import Mathlib

theorem Conjectures.MolsTen.HadamardColumnNegation : (∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) (j : Fin n), (∀ i k : Fin n, H i k = 1 ∨ H i k = -1) → H * H.transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) → (∀ i k : Fin n, (Matrix.of fun a b => if b = j then -H a b else H a b) i k = 1 ∨ (Matrix.of fun a b => if b = j then -H a b else H a b) i k = -1) ∧ (Matrix.of fun a b => if b = j then -H a b else H a b) * (Matrix.of fun a b => if b = j then -H a b else H a b).transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  intro n H j hs hh
  constructor
  · intro i k
    simp only [Matrix.of_apply]
    split
    · rcases hs i k with e | e <;> simp [e]
    · exact hs i k
  · rw [← hh]
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    split <;> simp
