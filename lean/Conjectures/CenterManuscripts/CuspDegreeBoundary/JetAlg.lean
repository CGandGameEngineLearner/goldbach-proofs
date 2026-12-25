import Mathlib

/-! First-order jet algebra: j^2 = 0. -/

namespace CDB

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem zpow_jet (j : R) (hj : j ^ 2 = 0) (c : ℚ) (hc : c ≠ 0) (r : R) (u : Rˣ)
    (hu : (u : R) = algebraMap ℚ R c * (1 + j * r)) (n : ℤ) :
    ((u ^ n : Rˣ) : R) = algebraMap ℚ R (c ^ n) * (1 + (n : R) * j * r) := by
  have hinv : ((u⁻¹ : Rˣ) : R) = algebraMap ℚ R c⁻¹ * (1 - j * r) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hu]
    have : algebraMap ℚ R c * algebraMap ℚ R c⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]
    linear_combination (1 - j * r) * (1 + j * r) * this - r ^ 2 * hj
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, hu, zpow_add_one₀ hc, map_mul]
    push_cast
    linear_combination (algebraMap ℚ R (c ^ (i : ℤ)) * algebraMap ℚ R c * (i : R) * r ^ 2) * hj
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, zpow_sub_one₀ hc, map_mul]
    push_cast
    linear_combination (-(algebraMap ℚ R (c ^ (-(i : ℤ))) * algebraMap ℚ R c⁻¹ * (-(i : R)) * r ^ 2)) * hj

theorem prod_jet {ι : Type*} (s : Finset ι) (j : R) (hj : j ^ 2 = 0) (c : ι → ℚ) (r : ι → R) :
    ∏ i ∈ s, (algebraMap ℚ R (c i) * (1 + j * r i)) =
      algebraMap ℚ R (∏ i ∈ s, c i) * (1 + j * ∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, ih, map_mul]
    linear_combination (algebraMap ℚ R (c a) * algebraMap ℚ R (∏ i ∈ s, c i) * r a *
      ∑ i ∈ s, r i) * hj

end CDB
