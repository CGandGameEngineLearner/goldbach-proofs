import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.Basic

theorem Conjectures.Langlands.BlockEuler : (by
  classical
  exact ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) (t : ℂ), (1 - t • Matrix.fromBlocks A 0 0 B).det = (1-t • A).det * (1-t • B).det) := by
  -- Volume 4, C4 (C3). The Euler operator on the Frobenius sum is block diagonal.
  -- https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md
  intro n m A B t
  have h : 1 - t • Matrix.fromBlocks A 0 0 B = Matrix.fromBlocks (1 - t • A) 0 0 (1 - t • B) := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  rw [h, Matrix.det_fromBlocks_zero₂₁]
