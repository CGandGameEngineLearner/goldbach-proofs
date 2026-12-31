-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Maass.Further.Relation
open Finset Polynomial

variable {z : ℂ}

theorem trace_pow {A : Matrix (Fin 2) (Fin 2) ℂ} (h : z ≠ 0) (d : A.det = 1) (t : A.trace = z + z⁻¹) :
    ∀ k : ℕ, (A ^ k).trace = z ^ k + (z ^ k)⁻¹
  | 0 => by norm_num
  | 1 => by simpa
  | k + 2 => by
    have e : A ^ 2 = A.trace • A - A.det • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
    rw [pow_add A, e, d, t, one_smul, mul_sub, Matrix.mul_smul, ← pow_succ, mul_one, Matrix.trace_sub, Matrix.trace_smul,
      trace_pow h d t k, trace_pow h d t (k + 1), smul_eq_mul]
    field_simp
    ring

end Maass.Further.Relation
