import Mathlib

theorem Conjectures.MolsTen.GomoryChvatalCutCertificate : ∀ (n : ℕ) (a x : Fin n → ℤ) (b : ℝ), ∑ i, (a i * x i : ℝ) ≤ b → ∑ i, (a i * x i : ℝ) ≤ (⌊b⌋ : ℝ) := by
  intro n a x b h
  have hsum : ∑ i, (a i * x i : ℝ) = ((∑ i, a i * x i : ℤ) : ℝ) := by
    push_cast
    rfl
  have hle : (∑ i, a i * x i) ≤ ⌊b⌋ := by
    rw [Int.le_floor]
    rw [← hsum]
    exact h
  rw [hsum]
  exact_mod_cast hle
