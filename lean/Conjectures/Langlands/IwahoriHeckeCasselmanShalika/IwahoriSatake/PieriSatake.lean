
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The integral alternant version of the minuscule Pieri rule. -/



noncomputable section

namespace LFInfra.IwahoriSatake.Pieri

open Finset MvPolynomial
variable {n : ℕ}

/-- Column j has exponent μ j, with no regularity assumption on μ. -/
def alternant (μ : Fin n → ℕ) : MvPolynomial (Fin n) ℤ :=
  (Matrix.of fun i j => (X i : MvPolynomial (Fin n) ℤ) ^ μ j).det

def step (μ : Fin n → ℕ) (S : Finset (Fin n)) (j : Fin n) : ℕ :=
  μ j + if j ∈ S then 1 else 0

theorem repeated {μ : Fin n → ℕ} {i j : Fin n} (hne : i ≠ j) (he : μ i = μ j) :
    alternant μ = 0 := by
  apply Matrix.det_zero_of_column_eq hne
  intro k
  simp only [Matrix.of_apply, he]

theorem permuted_esymm (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    esymm (Fin n) ℤ r =
      ∑ S ∈ powersetCard r univ, ∏ i ∈ S, (X (σ i) : MvPolynomial (Fin n) ℤ) := by
  conv => lhs; rw [← rename_esymm (Fin n) ℤ r σ]
  simp only [esymm, map_sum, map_prod, rename_X]

theorem shifted_term (σ : Equiv.Perm (Fin n)) (μ : Fin n → ℕ) (S : Finset (Fin n)) :
    (∏ i, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ step μ S i) =
      (∏ i, X (σ i) ^ μ i) * ∏ i ∈ S, X (σ i) := by
  simp only [step, pow_add, prod_mul_distrib]
  congr 1
  have h (i : Fin n) : (X (σ i) : MvPolynomial (Fin n) ℤ) ^
      (if i ∈ S then 1 else 0 : ℕ) = if i ∈ S then X (σ i) else 1 := by
    split <;> simp
  simp only [h, prod_ite_mem, univ_inter]

/-- Macdonald I (5.17), after multiplying by the Weyl denominator.
The formula also covers r = 0, r > n, and n = 0. -/
theorem pieri (μ : Fin n → ℕ) (r : ℕ) :
    alternant μ * esymm (Fin n) ℤ r =
      ∑ S ∈ powersetCard r univ, alternant (step μ S) := by
  simp only [alternant, Matrix.det_apply', Matrix.of_apply, sum_mul]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [permuted_esymm σ, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [shifted_term, mul_assoc]

open scoped Classical in
/-- For strictly decreasing exponents only the vertical strips remain. -/
theorem vertical_strips (μ : Fin n → ℕ) (h : StrictAnti μ) (r : ℕ) :
    alternant μ * esymm (Fin n) ℤ r =
      ∑ S ∈ (powersetCard r univ).filter (fun S => StrictAnti (step μ S)),
        alternant (step μ S) := by
  rw [pieri, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  split
  · rfl
  · rename_i bad
    unfold StrictAnti at bad
    push Not at bad
    obtain ⟨i, j, hij, hle⟩ := bad
    apply repeated (ne_of_lt hij)
    have := h hij
    unfold step at *
    split_ifs at * <;> omega

end LFInfra.IwahoriSatake.Pieri
