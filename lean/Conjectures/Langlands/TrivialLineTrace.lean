import Mathlib

/-- Trace of a block-diagonal matrix splits as the sum of the traces of the two diagonal blocks. -/
lemma trace_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) (D : Matrix n n ℂ) :
    (Matrix.fromBlocks A 0 0 D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks]

/-- Correspondence with the manuscript: Volume 6 (symplectic tower), Step V4.
Adjoining one trivial line (the block `1 : Matrix (Fin 1) (Fin 1) ℂ`) to a square matrix
over `ℂ` raises the trace of every positive power by exactly one, with no diagonalizability
hypothesis on the original matrix. -/
theorem Conjectures.Langlands.TrivialLineTrace : (by
  classical
  exact ∀ (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), 0 < k → ((Matrix.fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) ℂ))^k).trace=(A^k).trace+1) := by
  classical
  intro n k A hk
  rw [Matrix.fromBlocks_diagonal_pow]
  rw [trace_fromBlocks_diag]
  simp
