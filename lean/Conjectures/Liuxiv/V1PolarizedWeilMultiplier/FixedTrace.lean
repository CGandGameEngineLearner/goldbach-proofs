import Mathlib

namespace WeilPM
open Finset

variable {X V : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]

theorem coord (A : Matrix X X ℂ) (i j : X) :
    (Matrix.stdBasis ℂ X X).repr A (i,j) = A i j := by
  let b := Matrix.stdBasis ℂ X X
  have h := congrArg (fun M : Matrix X X ℂ => M i j) (b.sum_repr A)
  rw [Matrix.sum_apply,Fintype.sum_prod_type] at h
  simpa [b, Matrix.stdBasis_eq_single, Matrix.single_apply, ite_and] using h

theorem fixedTrace {W : V → Matrix X X ℂ} (b : Module.Basis V ℂ (Matrix X X ℂ))
    (hb : ∀ u, b u = W u) (U : Matrix.GeneralLinearGroup X ℂ)
    (s : V → V) (a : V → ℂˣ)
    (h : ∀ v, U.val * W v = (a v : ℂ) • (W (s v) * U.val)) :
    Matrix.trace U.val * Matrix.trace (U⁻¹).val =
      ∑ v, if s v = v then (a v : ℂ) else 0 := by
  let L : Module.End ℂ (Matrix X X ℂ) :=
    { toFun := fun M => U.val * M * U.inv
      map_add' := fun A B => by rw [mul_add, add_mul]
      map_smul' := fun c A => by
        change U.val * (c • A) * U.inv = c • (U.val * A * U.inv)
        rw [mul_smul_comm,smul_mul_assoc] }
  have hl (v : V) : L (b v) = (a v : ℂ) • b (s v) := by
    change U.val * b v * U.inv = _
    rw [hb,h,hb,smul_mul_assoc,mul_assoc,U.val_inv,mul_one]
  trans LinearMap.trace ℂ (Matrix X X ℂ) L
  · rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ X X)]
    rw [Matrix.trace,Matrix.trace,Matrix.trace,Fintype.sum_prod_type,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Matrix.diag_apply,Matrix.diag_apply,Matrix.diag_apply,LinearMap.toMatrix_apply,
      coord, Matrix.stdBasis_eq_single]
    change U.val i i * U.inv j j = (U.val * Matrix.single i j (1 : ℂ) * U.inv) i j
    rw [Matrix.mul_apply,Fintype.sum_eq_single j]
    · simp
    · intro u hu
      rw [Matrix.mul_single_apply_of_ne (1 : ℂ) i j i u hu U.val, zero_mul]
  · rw [LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
    apply sum_congr rfl
    intro v _
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,hl]
    by_cases he : s v = v <;> simp [he, Finsupp.single_apply,Ne.symm]

end WeilPM
