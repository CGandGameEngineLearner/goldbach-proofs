import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
Finite stability bounds used when replacing rough squarefree arithmetic weights.
The arithmetic estimate for the exceptional squareful support is a separate input.
-/
namespace MobiusRound15SquarefulStability

open scoped BigOperators

theorem abs_sq_sub_sq_le
    {a b U D : ℝ}
    (ha : |a| ≤ U) (hb : |b| ≤ U) (hD : |a - b| ≤ D) :
    |a ^ 2 - b ^ 2| ≤ 2 * U * D := by
  have hsum : |a + b| ≤ 2 * U := by
    calc
      |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ 2 * U := by linarith
  have hDnonneg : 0 ≤ D := le_trans (abs_nonneg _) hD
  calc
    |a ^ 2 - b ^ 2| = |a - b| * |a + b| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ D * (2 * U) := mul_le_mul hD hsum (abs_nonneg _) hDnonneg
    _ = 2 * U * D := by ring

theorem abs_positive_part_sub_le
    {a b D : ℝ} (hD : |a - b| ≤ D) :
    |max a 0 - max b 0| ≤ D := by
  have hDnonneg : 0 ≤ D := le_trans (abs_nonneg _) hD
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · simpa [max_eq_left ha, max_eq_left hb] using hD
    · have hbneg : b < 0 := lt_of_not_ge hb
      rw [max_eq_left ha, max_eq_right (le_of_lt hbneg), sub_zero, abs_of_nonneg ha]
      have hupper := (abs_le.mp hD).2
      linarith
  · have haneg : a < 0 := lt_of_not_ge ha
    by_cases hb : 0 ≤ b
    · rw [max_eq_right (le_of_lt haneg), max_eq_left hb, zero_sub, abs_neg,
        abs_of_nonneg hb]
      have hlower := (abs_le.mp hD).1
      linarith
    · have hbneg : b < 0 := lt_of_not_ge hb
      rw [max_eq_right (le_of_lt haneg), max_eq_right (le_of_lt hbneg),
        sub_self, abs_zero]
      exact hDnonneg

theorem abs_sum_sub_sum_le_sum
    {ι : Type*} (F : Finset ι) (a b D : ι → ℝ)
    (hD : ∀ i, i ∈ F → |a i - b i| ≤ D i) :
    |(∑ i ∈ F, a i) - (∑ i ∈ F, b i)| ≤ ∑ i ∈ F, D i := by
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ F, (a i - b i)| ≤ ∑ i ∈ F, |a i - b i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ F, D i := Finset.sum_le_sum fun i hi => hD i hi

theorem weighted_energy_stability
    {ι : Type*} (F : Finset ι) (a b U D weight : ι → ℝ)
    (hw : ∀ i, i ∈ F → 0 ≤ weight i)
    (ha : ∀ i, i ∈ F → |a i| ≤ U i)
    (hb : ∀ i, i ∈ F → |b i| ≤ U i)
    (hD : ∀ i, i ∈ F → |a i - b i| ≤ D i) :
    |(∑ i ∈ F, weight i * (a i) ^ 2) -
      (∑ i ∈ F, weight i * (b i) ^ 2)| ≤
      ∑ i ∈ F, weight i * (2 * U i * D i) := by
  apply abs_sum_sub_sum_le_sum F
  intro i hi
  calc
    |weight i * (a i) ^ 2 - weight i * (b i) ^ 2| =
        weight i * |(a i) ^ 2 - (b i) ^ 2| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
    _ ≤ weight i * (2 * U i * D i) :=
      mul_le_mul_of_nonneg_left (abs_sq_sub_sq_le (ha i hi) (hb i hi) (hD i hi))
        (hw i hi)

theorem positive_part_sum_stability
    {ι : Type*} (F : Finset ι) (a b D : ι → ℝ)
    (hD : ∀ i, i ∈ F → |a i - b i| ≤ D i) :
    |(∑ i ∈ F, max (a i) 0) - (∑ i ∈ F, max (b i) 0)| ≤
      ∑ i ∈ F, D i := by
  apply abs_sum_sub_sum_le_sum F
  intro i hi
  exact abs_positive_part_sub_le (hD i hi)

theorem compensated_positive_part_sum_stability
    {ι : Type*} (F : Finset ι) (a b compensation D : ι → ℝ)
    (hD : ∀ i, i ∈ F → |a i - b i| ≤ D i) :
    |(∑ i ∈ F, max (a i - compensation i) 0) -
      (∑ i ∈ F, max (b i - compensation i) 0)| ≤
      ∑ i ∈ F, D i := by
  apply positive_part_sum_stability F
  intro i hi
  have h := hD i hi
  convert h using 1; ring_nf


end MobiusRound15SquarefulStability

theorem Conjectures.Goldbach.SquarefulStability :
    (∀ {ι : Type*} (F : Finset ι) (a b U D weight : ι → ℝ), (∀ i, i ∈ F → 0 ≤ weight i) → (∀ i, i ∈ F → |a i| ≤ U i) → (∀ i, i ∈ F → |b i| ≤ U i) → (∀ i, i ∈ F → |a i - b i| ≤ D i) → |(∑ i ∈ F, weight i * (a i) ^ 2) - (∑ i ∈ F, weight i * (b i) ^ 2)| ≤ ∑ i ∈ F, weight i * (2 * U i * D i)) := by
  intro ι F a b U D weight hw ha hb hD
  exact MobiusRound15SquarefulStability.weighted_energy_stability F a b U D weight hw ha hb hD
