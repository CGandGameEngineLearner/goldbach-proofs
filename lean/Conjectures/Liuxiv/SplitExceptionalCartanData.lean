module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Integral Cartan calculations in types G₂, F₄, E₈ and E₇

Arithmetic for Lemma 11.1 (pp. 125–127) of liuxiv:2612.0205v2. The coordinates
of a cocharacter are in the simple coroot basis. Row i of the Cartan matrix
evaluates the i-th simple root. Thus the all-ones right hand side tests ρ∨.

The edge between vertices 2 and 3 in type F₄ is oriented by the displayed
matrix (one-based numbering). For E₇ and E₈ the chain starts at 0, continues
through 2 and 3, and the remaining vertex 1 is adjacent to 3 (zero-based).
The triangular certificates use integer row combinations. The determinant
proofs reduce to matrix products and products of diagonal entries.
-/

open Matrix
open scoped BigOperators

namespace Liuxiv.SplitExceptionalCartanData

def simpleRoot {n : ℕ} (k : Fin n) : Fin n → ℤ := Pi.single k 1

theorem rootPair_simpleRoot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} (i j : Fin n) :
    dotProduct (simpleRoot i) (A.mulVec (simpleRoot j)) = A i j := by
  unfold simpleRoot
  rw [mulVec_single_one, single_dotProduct, one_mul]
  rfl

/-- An integer elimination certificate.  If L A = U with triangular L and U,
their diagonals suffice to certify the determinant of A, without division. -/
private theorem detFromElimination {n : ℕ} (A L U : Matrix (Fin n) (Fin n) ℤ) (d : ℤ)
    (hL : ∀ i j, i < j → L i j = 0) (hU : ∀ i j, j < i → U i j = 0)
    (h : L * A = U) (hn : (∏ i, L i i) ≠ 0)
    (hp : ∏ i, U i i = (∏ i, L i i) * d) : A.det = d := by
  have h₁ : L.IsLowerTriangular := hL
  have h₂ : U.IsUpperTriangular := hU
  have h₃ := congrArg Matrix.det h
  rw [det_mul, det_of_isLowerTriangular L h₁, det_of_isUpperTriangular h₂, hp] at h₃
  exact mul_left_cancel₀ hn h₃

/-- A left inverse determines the solution of the all-ones system. -/
private theorem uniqueOfLeftInverse {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ)
    (h : B * A = (1 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (v w : Fin n → ℤ) (hv : ∀ k, (A *ᵥ v) k = 1)
    (hw : B *ᵥ (fun _ => (1 : ℤ)) = w) :
    v = w := by
  have e := congrArg (fun u => B *ᵥ u) (show A *ᵥ v = (fun _ => (1 : ℤ)) from funext hv)
  simpa only [mulVec_mulVec, h, one_smul, one_mulVec, hw] using e

/-! ### Type G2 -/

def cartanG2 : Matrix (Fin 2) (Fin 2) ℤ :=
    !![2, -1;
       -3, 2]

theorem cartanG2_det : cartanG2.det = 1 := by
  rw [det_fin_two]
  decide

def adjG2 : Matrix (Fin 2) (Fin 2) ℤ :=
    !![2, 1;
       3, 2]

theorem adjG2_mul_cartanG2 : adjG2 * cartanG2 = (1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def rhoDualG2 : Fin 2 → ℤ := ![3, 5]

theorem cartanG2_mulVec_rhoDualG2 (k : Fin 2) : (cartanG2 *ᵥ rhoDualG2) k = 1 := by
  fin_cases k <;> decide

theorem rhoDualG2_unique (v : Fin 2 → ℤ)
    (hv : ∀ k : Fin 2, (cartanG2 *ᵥ v) k = 1) : v = rhoDualG2 := by
  apply uniqueOfLeftInverse cartanG2 adjG2 adjG2_mul_cartanG2 v rhoDualG2 hv
  funext k
  fin_cases k <;> decide

/-! ### Type F4 -/

def cartanF4 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![2, -1, 0, 0;
       -1, 2, -2, 0;
       0, -1, 2, -1;
       0, 0, -1, 2]

private def lowerF4 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![1, 0, 0, 0;
       1, 2, 0, 0;
       1, 2, 3, 0;
       1, 2, 3, 2]

private def upperF4 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![2, -1, 0, 0;
       0, 3, -4, 0;
       0, 0, 2, -3;
       0, 0, 0, 1]

theorem cartanF4_det : cartanF4.det = 1 := by
  apply detFromElimination cartanF4 lowerF4 upperF4
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · norm_num [Fin.prod_univ_succ, lowerF4]
  · norm_num [Fin.prod_univ_succ, lowerF4, upperF4]

def adjF4 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![2, 3, 4, 2;
       3, 6, 8, 4;
       2, 4, 6, 3;
       1, 2, 3, 2]

theorem adjF4_mul_cartanF4 : adjF4 * cartanF4 = (1 : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def rhoDualF4 : Fin 4 → ℤ := ![11, 21, 15, 8]

theorem cartanF4_mulVec_rhoDualF4 (k : Fin 4) : (cartanF4 *ᵥ rhoDualF4) k = 1 := by
  fin_cases k <;> decide

theorem rhoDualF4_unique (v : Fin 4 → ℤ)
    (hv : ∀ k : Fin 4, (cartanF4 *ᵥ v) k = 1) : v = rhoDualF4 := by
  apply uniqueOfLeftInverse cartanF4 adjF4 adjF4_mul_cartanF4 v rhoDualF4 hv
  funext k
  fin_cases k <;> decide

/-! ### Type E8 -/

def cartanE8 : Matrix (Fin 8) (Fin 8) ℤ :=
    !![2, 0, -1, 0, 0, 0, 0, 0;
       0, 2, 0, -1, 0, 0, 0, 0;
       -1, 0, 2, -1, 0, 0, 0, 0;
       0, -1, -1, 2, -1, 0, 0, 0;
       0, 0, 0, -1, 2, -1, 0, 0;
       0, 0, 0, 0, -1, 2, -1, 0;
       0, 0, 0, 0, 0, -1, 2, -1;
       0, 0, 0, 0, 0, 0, -1, 2]

private def lowerE8 : Matrix (Fin 8) (Fin 8) ℤ :=
    !![1, 0, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0, 0;
       1, 0, 2, 0, 0, 0, 0, 0;
       2, 3, 4, 6, 0, 0, 0, 0;
       2, 3, 4, 6, 5, 0, 0, 0;
       2, 3, 4, 6, 5, 4, 0, 0;
       2, 3, 4, 6, 5, 4, 3, 0;
       2, 3, 4, 6, 5, 4, 3, 2]

private def upperE8 : Matrix (Fin 8) (Fin 8) ℤ :=
    !![2, 0, -1, 0, 0, 0, 0, 0;
       0, 2, 0, -1, 0, 0, 0, 0;
       0, 0, 3, -2, 0, 0, 0, 0;
       0, 0, 0, 5, -6, 0, 0, 0;
       0, 0, 0, 0, 4, -5, 0, 0;
       0, 0, 0, 0, 0, 3, -4, 0;
       0, 0, 0, 0, 0, 0, 2, -3;
       0, 0, 0, 0, 0, 0, 0, 1]

theorem cartanE8_det : cartanE8.det = 1 := by
  apply detFromElimination cartanE8 lowerE8 upperE8
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · norm_num [Fin.prod_univ_succ, lowerE8]
  · norm_num [Fin.prod_univ_succ, lowerE8, upperE8]

def adjE8 : Matrix (Fin 8) (Fin 8) ℤ :=
    !![4, 5, 7, 10, 8, 6, 4, 2;
       5, 8, 10, 15, 12, 9, 6, 3;
       7, 10, 14, 20, 16, 12, 8, 4;
       10, 15, 20, 30, 24, 18, 12, 6;
       8, 12, 16, 24, 20, 15, 10, 5;
       6, 9, 12, 18, 15, 12, 8, 4;
       4, 6, 8, 12, 10, 8, 6, 3;
       2, 3, 4, 6, 5, 4, 3, 2]

theorem adjE8_mul_cartanE8 : adjE8 * cartanE8 = (1 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

def rhoDualE8 : Fin 8 → ℤ := ![46, 68, 91, 135, 110, 84, 57, 29]

theorem cartanE8_mulVec_rhoDualE8 (k : Fin 8) : (cartanE8 *ᵥ rhoDualE8) k = 1 := by
  fin_cases k <;> decide

theorem rhoDualE8_unique (v : Fin 8 → ℤ)
    (hv : ∀ k : Fin 8, (cartanE8 *ᵥ v) k = 1) : v = rhoDualE8 := by
  apply uniqueOfLeftInverse cartanE8 adjE8 adjE8_mul_cartanE8 v rhoDualE8 hv
  funext k
  fin_cases k <;> decide

/-! ### Type E7 -/

def cartanE7 : Matrix (Fin 7) (Fin 7) ℤ :=
    !![2, 0, -1, 0, 0, 0, 0;
       0, 2, 0, -1, 0, 0, 0;
       -1, 0, 2, -1, 0, 0, 0;
       0, -1, -1, 2, -1, 0, 0;
       0, 0, 0, -1, 2, -1, 0;
       0, 0, 0, 0, -1, 2, -1;
       0, 0, 0, 0, 0, -1, 2]

private def lowerE7 : Matrix (Fin 7) (Fin 7) ℤ :=
    !![1, 0, 0, 0, 0, 0, 0;
       0, 1, 0, 0, 0, 0, 0;
       1, 0, 2, 0, 0, 0, 0;
       2, 3, 4, 6, 0, 0, 0;
       2, 3, 4, 6, 5, 0, 0;
       2, 3, 4, 6, 5, 4, 0;
       2, 3, 4, 6, 5, 4, 3]

private def upperE7 : Matrix (Fin 7) (Fin 7) ℤ :=
    !![2, 0, -1, 0, 0, 0, 0;
       0, 2, 0, -1, 0, 0, 0;
       0, 0, 3, -2, 0, 0, 0;
       0, 0, 0, 5, -6, 0, 0;
       0, 0, 0, 0, 4, -5, 0;
       0, 0, 0, 0, 0, 3, -4;
       0, 0, 0, 0, 0, 0, 2]

theorem cartanE7_det : cartanE7.det = 2 := by
  apply detFromElimination cartanE7 lowerE7 upperE7
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · norm_num [Fin.prod_univ_succ, lowerE7]
  · norm_num [Fin.prod_univ_succ, lowerE7, upperE7]

def adjE7 : Matrix (Fin 7) (Fin 7) ℤ :=
    !![4, 4, 6, 8, 6, 4, 2;
       4, 7, 8, 12, 9, 6, 3;
       6, 8, 12, 16, 12, 8, 4;
       8, 12, 16, 24, 18, 12, 6;
       6, 9, 12, 18, 15, 10, 5;
       4, 6, 8, 12, 10, 8, 4;
       2, 3, 4, 6, 5, 4, 3]

theorem adjE7_mul_cartanE7 : adjE7 * cartanE7 = (2 : ℤ) • (1 : Matrix (Fin 7) (Fin 7) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem not_integrality_rhoDualE7 : ¬ ∃ v : Fin 7 → ℤ, ∀ k : Fin 7, (cartanE7 *ᵥ v) k = 1 := by
  rintro ⟨v, hv⟩
  have e : (2 : ℤ) • v = adjE7 *ᵥ (fun _ => (1 : ℤ)) := by
    rw [← show cartanE7 *ᵥ v = (fun _ => (1 : ℤ)) from funext hv, mulVec_mulVec,
      adjE7_mul_cartanE7, smul_mulVec, one_mulVec]
  have sums : (adjE7 *ᵥ fun _ => (1 : ℤ)) = ![34, 49, 66, 96, 75, 52, 27] := by
    funext k
    fin_cases k <;> decide
  have h : 2 * v 1 = 49 := congrFun (e.trans sums) 1
  omega

end Liuxiv.SplitExceptionalCartanData
