import Mathlib

/-! Finite perturbation lemmas only. Analytic endpoint counts are explicit inputs. -/
namespace MobiusDeletionStability20261213
open scoped BigOperators
variable {ι : Type*}

theorem abs_sum_sub_sum_le (F : Finset ι) (j k e : ι → ℝ)
    (he : ∀ i ∈ F, |j i - k i| ≤ e i) :
    |(∑ i ∈ F, j i) - ∑ i ∈ F, k i| ≤ ∑ i ∈ F, e i := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum he)

theorem positive_part_lipschitz (x y : ℝ) :
    |max x 0 - max y 0| ≤ |x-y| := by
  simpa using abs_max_sub_max_le_max x 0 y 0

theorem positive_sum_stability (F : Finset ι) (j k e : ι → ℝ)
    (he : ∀ i ∈ F, |j i - k i| ≤ e i) :
    |(∑ i ∈ F, max (j i) 0) - ∑ i ∈ F, max (k i) 0| ≤ ∑ i ∈ F, e i := by
  apply abs_sum_sub_sum_le
  intro i hi
  exact (positive_part_lipschitz _ _).trans (he i hi)

theorem weighted_square_point_stability (x y w e C : ℝ)
    (hw : 0 ≤ w) (he : |x-y| ≤ e) (hC : w*(|x|+|y|) ≤ C) :
    |w*x^2-w*y^2| ≤ C*e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans he
  calc
    |w*x^2-w*y^2| = w*(|x-y| * |x+y|) := by
      rw [show w*x^2-w*y^2 = w*((x-y)*(x+y)) by ring, abs_mul,
        abs_of_nonneg hw, abs_mul]
    _ ≤ w*(|x-y| * (|x|+|y|)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_add_le x y) (abs_nonneg _)) hw
    _ = (w*(|x|+|y|)) * |x-y| := by ring
    _ ≤ (w*(|x|+|y|)) * e :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hw (add_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ ≤ C*e := mul_le_mul_of_nonneg_right hC he0

theorem weighted_square_sum_stability (F : Finset ι) (j k w e : ι → ℝ) (C : ℝ)
    (hw : ∀ i ∈ F, 0 ≤ w i)
    (he : ∀ i ∈ F, |j i-k i| ≤ e i)
    (hC : ∀ i ∈ F, w i*(|j i|+|k i|) ≤ C) :
    |(∑ i ∈ F, w i*(j i)^2) - ∑ i ∈ F, w i*(k i)^2| ≤ C*∑ i ∈ F, e i := by
  rw [Finset.mul_sum]
  apply abs_sum_sub_sum_le
  intro i hi
  exact weighted_square_point_stability _ _ _ _ _ (hw i hi) (he i hi) (hC i hi)

theorem bounded_product_stability (a b c d : ℝ)
    (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a*b-c*d| ≤ |a-c|+|b-d| := by
  calc
    |a*b-c*d| = |(a-c)*b+c*(b-d)| := by congr 1; ring
    _ ≤ |(a-c)*b|+|c*(b-d)| := abs_add_le _ _
    _ = |a-c| * |b|+|c| * |b-d| := by rw [abs_mul, abs_mul]
    _ ≤ |a-c|+|b-d| := by
      nlinarith [abs_nonneg (a-c), abs_nonneg (b-d)]

end MobiusDeletionStability20261213

theorem Conjectures.Goldbach.DeletionStability :
    (∀ {ι : Type*} (F : Finset ι) (j k w e : ι → ℝ) (C : ℝ), (∀ i ∈ F, 0 ≤ w i) → (∀ i ∈ F, |j i-k i| ≤ e i) → (∀ i ∈ F, w i*(|j i|+|k i|) ≤ C) → |(∑ i ∈ F, w i*(j i)^2) - ∑ i ∈ F, w i*(k i)^2| ≤ C*∑ i ∈ F, e i) := by
  intro ι F j k w e C hw he hC
  exact MobiusDeletionStability20261213.weighted_square_sum_stability F j k w e C hw he hC
