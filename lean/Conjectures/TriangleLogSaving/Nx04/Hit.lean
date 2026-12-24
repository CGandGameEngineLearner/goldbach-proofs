import Conjectures.TriangleLogSaving.Nx04.Incidence
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace XFour
open Finset

/- Take the common midpoint to be 3 everywhere except at 23, 107 and 110,
where it is 6, 51 and 459. This gives total mass 1020 and mass 510 on
each of rows 6, 17 and 131. The two perturbations are opposite. Their
signed row sums agree on the other rows and have opposite signs on
these three. We check the resulting positive integer witnesses directly. -/
namespace HitCert
def a (x : ℕ) : ℤ := ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
  3,3,3,6,3,3,3,3,3,3,3,3,4,3,2,2,3,3,3,3,
  3,3,3,3,3,3,3,3,3,2,2,5,1,2,4,3,2,3,3,4,
  2,2,2,4,4,2,4,1,4,3,3,3,4,3,5,2,3,3,3,3,
  3,3,3,4,1,4,3,3,4,3,3,3,3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,51,3,3,457,3,3,3,3,4,3,3,4,2,
  3,2,4,3,4,2,3,3,4,4,2,1,4,2,3,3,2,3,3,4,
  2,2,3,3,3,3,3,3,3,3,3,3,3,3,2,4,4,4,3,3,
  3,3,4,3,4,2,4,3,5,2,4] : List ℤ).getD x 0
def b (x : ℕ) : ℤ := ([3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,
  3,3,3,6,3,3,3,3,3,3,3,3,2,3,4,4,3,3,3,3,
  3,3,3,3,3,3,3,3,3,4,4,1,5,4,2,3,4,3,3,2,
  4,4,4,2,2,4,2,5,2,3,3,3,2,3,1,4,3,3,3,3,
  3,3,3,2,5,2,3,3,2,3,3,3,3,3,3,3,3,3,3,3,
  3,3,3,3,3,3,3,51,3,3,461,3,3,3,3,2,3,3,2,4,
  3,4,2,3,2,4,3,3,2,2,4,5,2,4,3,3,4,3,3,2,
  4,4,3,3,3,3,3,3,3,3,3,3,3,3,4,2,2,2,3,3,
  3,3,2,3,2,4,2,3,1,4,2] : List ℤ).getD x 0

def readZ (f : ℕ → ℤ) (i : ℕ) : ℤ := 1020 - 2 * ∑ x ∈ r i, f x

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma total : (∑ x ∈ D, a x) = 1020 ∧ (∑ x ∈ D, b x) = 1020 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma positive : ∀ x ∈ D, 0 < a x ∧ 0 < b x := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma count : (D.filter fun x => a x ≠ b x).card = 56 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
lemma same : ∀ i ∈ I, (readZ a i)^2 = (readZ b i)^2 := by decide +kernel

lemma lift (f : ℕ → ℤ) (ht : ∑ x ∈ D, f x = 1020) (i : ℕ) (hi : i ∈ I) :
    sc (fun x => (f x : ℝ)) (r i) = (readZ f i : ℝ) := by
  have h (x : ℕ) : (if x ∈ r i then -(f x : ℝ) else (f x : ℝ)) =
      (f x : ℝ) - 2 * (if x ∈ r i then (f x : ℝ) else 0) := by split <;> ring
  unfold sc readZ
  simp_rw [h]
  rw [sum_sub_distrib, ← mul_sum, sum_ite_mem, inter_eq_right.mpr (rowOK i hi).1,
    ← Int.cast_sum, ht, Int.cast_sub, Int.cast_mul, Int.cast_sum]
  norm_num
end HitCert

open HitCert in
open scoped Classical in
theorem hit : ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x) ∧ (∀ x ∈ D, 0 < v x) ∧
    (∀ i ∈ I, sc w (r i)^2 = sc v (r i)^2) ∧ (D.filter fun x => w x ≠ v x).card = 56 := by
  refine ⟨fun x => (a x : ℝ), fun x => (b x : ℝ), ?_, ?_, ?_, ?_⟩
  · exact fun x hx => Int.cast_pos.mpr (positive x hx).1
  · exact fun x hx => Int.cast_pos.mpr (positive x hx).2
  · intro i hi
    rw [lift a total.1 i hi, lift b total.2 i hi, ← Int.cast_pow, ← Int.cast_pow, same i hi]
  · simpa only [ne_eq, Int.cast_inj] using count

end XFour
