
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases


/-!
# Four by four matrices in the symplectic basis

Keep products factored into scalar dot products. This allows repeated multiplication
of sparse matrices without unfolding the sums inside every subsequent entry.
-/

namespace LFInfra.RootTits.C2

open Matrix

variable {R : Type*}

/-- The index order is `e₁, e₂, f₁, f₂` with `fᵢ` paired with `eᵢ`. -/
def four (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  fromBlocks !![a11, a12; a21, a22] !![a13, a14; a23, a24]
    !![a31, a32; a41, a42] !![a33, a34; a43, a44]

theorem four_mul [CommRing R] (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44
    b11 b12 b13 b14 b21 b22 b23 b24 b31 b32 b33 b34 b41 b42 b43 b44 : R) :
    four a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 *
      four b11 b12 b13 b14 b21 b22 b23 b24 b31 b32 b33 b34 b41 b42 b43 b44 =
    four
      (a11 * b11 + a12 * b21 + a13 * b31 + a14 * b41)
      (a11 * b12 + a12 * b22 + a13 * b32 + a14 * b42)
      (a11 * b13 + a12 * b23 + a13 * b33 + a14 * b43)
      (a11 * b14 + a12 * b24 + a13 * b34 + a14 * b44)
      (a21 * b11 + a22 * b21 + a23 * b31 + a24 * b41)
      (a21 * b12 + a22 * b22 + a23 * b32 + a24 * b42)
      (a21 * b13 + a22 * b23 + a23 * b33 + a24 * b43)
      (a21 * b14 + a22 * b24 + a23 * b34 + a24 * b44)
      (a31 * b11 + a32 * b21 + a33 * b31 + a34 * b41)
      (a31 * b12 + a32 * b22 + a33 * b32 + a34 * b42)
      (a31 * b13 + a32 * b23 + a33 * b33 + a34 * b43)
      (a31 * b14 + a32 * b24 + a33 * b34 + a34 * b44)
      (a41 * b11 + a42 * b21 + a43 * b31 + a44 * b41)
      (a41 * b12 + a42 * b22 + a43 * b32 + a44 * b42)
      (a41 * b13 + a42 * b23 + a43 * b33 + a44 * b43)
      (a41 * b14 + a42 * b24 + a43 * b34 + a44 * b44) := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [four, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, add_assoc]

theorem four_transpose (a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44 : R) :
    (four a11 a12 a13 a14 a21 a22 a23 a24 a31 a32 a33 a34 a41 a42 a43 a44)ᵀ =
    four a11 a21 a31 a41 a12 a22 a32 a42 a13 a23 a33 a43 a14 a24 a34 a44 := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl

variable [CommRing R]

theorem four_one :
    (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) = four 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1 := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl

theorem four_J :
    J (Fin 2) R = four 0 0 (-1) 0 0 0 0 (-1) 1 0 0 0 0 1 0 0 := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [J, four]

theorem four_diagonal (a b c d : R) :
    diagonal (Sum.elim ![a, b] ![c, d]) = four a 0 0 0 0 b 0 0 0 0 c 0 0 0 0 d := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl

end LFInfra.RootTits.C2
