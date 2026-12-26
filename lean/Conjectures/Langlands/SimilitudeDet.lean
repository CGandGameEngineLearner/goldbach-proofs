import Mathlib

/-- Volume 7, I.1 (07-classical-descent/paper.md, §I.1):
if an invertible form matrix is scaled by a change of basis,
the square of the determinant of the change of basis equals
the simplex multiplier raised to the dimension. -/
theorem Conjectures.Langlands.SimilitudeDet : (by
  classical
  exact ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), B.det ≠ 0 → A.transpose*B*A=c • B → A.det^2=c^n) := by
  intro n A B c hB h
  have hdet : (A.transpose * B * A).det = (c • B).det := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
    Fintype.card_fin] at hdet
  have h' : (A.det * A.det) * B.det = c ^ n * B.det := by
    calc (A.det * A.det) * B.det = (A.det * B.det) * A.det := by ring
      _ = c ^ n * B.det := hdet
  have h2 : A.det * A.det = c ^ n := mul_right_cancel₀ hB h'
  simpa [pow_two] using h2
