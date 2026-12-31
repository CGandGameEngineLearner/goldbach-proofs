-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Finsupp.Weight

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Finset IsUltrametricDist

variable [Datum] {x : ℕ → Cl} {k : ℕ} {B W : ℝ≥0} {a b : Cl}

theorem nnnorm_add_le_of_le (h : ‖a‖₊ ≤ B) (k : ‖b‖₊ ≤ B) : ‖a + b‖₊ ≤ B := (nnnorm_add_le_max ..).trans (max_le h k)
theorem nnnorm_sub_le_of_le (h : ‖a‖₊ ≤ B) (k : ‖b‖₊ ≤ B) : ‖a - b‖₊ ≤ B := sub_eq_add_neg a b ▸ nnnorm_add_le_of_le h (by simpa)

theorem nnnorm_eq_of_sub_lt (h : ‖a - b‖₊ < ‖b‖₊) : ‖a‖₊ = ‖b‖₊ := by
  simpa [h.le] using nnnorm_add_eq_max_of_nnnorm_ne_nnnorm h.ne

open Polynomial in
theorem exists_weights (inj : Injective x) (int : ∀ j, ‖x j‖₊ ≤ 1) (h : ∀ i < k, ∏ j ∈ (range k).erase i, ‖x i - x j‖₊⁻¹ ≤ W) (m : ℕ) :
    ∃ w : ℕ → Cl, (∀ j < k, ‖w j‖₊ ≤ W) ∧ ∀ n < k, ∑ j ∈ range k, w j * x j ^ n = if m = n then 1 else 0 := by
  refine ⟨fun j => (Lagrange.basis (range k) x j).coeff m, fun i l => le_trans ?_ (h i l), fun n l => ?_⟩
  · simp only [Lagrange.basis]
    induction (range k).erase i using Finset.induction generalizing m with
    | empty => rw [prod_empty, coeff_one]; split <;> simp
    | insert j s n ih =>
      rw [prod_insert n, prod_insert n, Lagrange.basisDivisor, mul_assoc, coeff_C_mul, nnnorm_mul, nnnorm_inv, sub_mul, coeff_sub, coeff_C_mul]
      refine mul_le_mul_right (nnnorm_sub_le_of_le ?_ ((nnnorm_mul ..).trans_le (mul_le_of_le_one_of_le (int j) (ih m)))) _
      cases m <;> simp only [coeff_X_mul, coeff_X_mul_zero, ih, nnnorm_zero, zero_le]
  · have e := Lagrange.eq_interpolate (s := range k) (f := X ^ n) inj.injOn (by simpa)
    rw [← coeff_X_pow, e]; simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X]; simp only [mul_comm]

end SteinbergRankThree.Half
