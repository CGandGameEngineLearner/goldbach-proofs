import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Data

namespace KAO
open Finset

lemma expand_sum (adj : ℕ → ℕ → ℤ)
    (hpts : ∀ x ∈ D, (I.filter fun i => x ∈ r i) = pts x)
    (hc : ∀ j ∈ I, ∀ x ∈ D, (∑ i ∈ I, adj j i) - 2 * (∑ i ∈ pts x, adj j i) =
      if j = x then denominator else 0)
    (w : ℕ → ℝ) (j : ℕ) (hj : j ∈ I) :
    ∑ i ∈ I, (adj j i : ℝ) * sc w (r i) =
      if j ∈ D then (denominator : ℝ) * w j else 0 := by
  unfold sc
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_ite_eq D j (fun x => (denominator : ℝ) * w x)]
  refine sum_congr rfl fun x hx => ?_
  have hcol := congrArg (fun z : ℤ => (z : ℝ)) (hc j hj x hx)
  rw [← hpts x hx, sum_filter] at hcol
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, apply_ite (fun z : ℤ => (z : ℝ)),
    Int.cast_zero] at hcol
  have ht (i : ℕ) : (adj j i : ℝ) * (if x ∈ r i then -w x else w x) =
      ((adj j i : ℝ) - 2 * (if x ∈ r i then (adj j i : ℝ) else 0)) * w x := by
    split <;> ring
  simp_rw [ht]
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, hcol]
  split <;> simp

lemma expand (adj : ℕ → ℕ → ℤ)
    (hpts : ∀ x ∈ D, (I.filter fun i => x ∈ r i) = pts x)
    (hc : ∀ j ∈ I, ∀ x ∈ D, (∑ i ∈ I, adj j i) - 2 * (∑ i ∈ pts x, adj j i) =
      if j = x then denominator else 0)
    (hv : ∀ i ∈ I, vec i = (adj 171 i, adj 172 i, adj 173 i, adj 174 i))
    (w : ℕ → ℝ) :
    ((∀ i ∈ I, sc w (r i) = 0) → ∀ x ∈ D, w x = 0) ∧
    (∑ i ∈ I, ((vec i).1 : ℝ) * sc w (r i)) = 0 ∧
    (∑ i ∈ I, ((vec i).2.1 : ℝ) * sc w (r i)) = 0 ∧
    (∑ i ∈ I, ((vec i).2.2.1 : ℝ) * sc w (r i)) = 0 ∧
    (∑ i ∈ I, ((vec i).2.2.2 : ℝ) * sc w (r i)) = 0 := by
  have hsum := expand_sum adj hpts hc w
  have zero (j : ℕ) (hj : j ∈ I) (hn : j ∉ D) :
      (∑ i ∈ I, (adj j i : ℝ) * sc w (r i)) = 0 := by
    rw [hsum j hj, ite_eq_right hn]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h x hx
    have hx' : x ∈ I := mem_range.mpr (lt_trans (mem_range.mp hx) (by decide : 171 < 175))
    have hz := hsum x hx'
    rw [ite_eq_left hx, sum_eq_zero (fun i hi => by rw [h i hi, mul_zero])] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (by norm_num [denominator])
  · refine Eq.trans (sum_congr rfl ?_) (zero 171 (by decide) (by decide))
    intro i hi
    rw [hv i hi]
  · refine Eq.trans (sum_congr rfl ?_) (zero 172 (by decide) (by decide))
    intro i hi
    rw [hv i hi]
  · refine Eq.trans (sum_congr rfl ?_) (zero 173 (by decide) (by decide))
    intro i hi
    rw [hv i hi]
  · refine Eq.trans (sum_congr rfl ?_) (zero 174 (by decide) (by decide))
    intro i hi
    rw [hv i hi]

end KAO
