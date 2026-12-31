import Mathlib

namespace Dike
open Finset Real Filter
open scoped Classical Topology

private theorem triShift (T k : ℕ) (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    ∑ i ∈ range T, g (k + i) ≤ (∑ i ∈ range T, g i) + k := by
  have h := sum_range_add g k T
  rw [Nat.add_comm k T, sum_range_add] at h
  have hp : 0 ≤ ∑ i ∈ range k, g i := sum_nonneg fun i _ => (hg i).1
  have hq : ∑ i ∈ range k, g (T + i) ≤ (k : ℝ) := by
    simpa using sum_le_sum (s := range k) (fun i _ => (hg (T + i)).2)
  linarith

private theorem triRow (T d i m : ℕ) (hdm : d ≤ m) (g : ℕ → ℝ) (x : ℝ) (hx : x ≤ 1)
    (hg : ∀ j, T ≤ j → g j = 1) :
    ∑ k ∈ range d, (x - g (k + 1 + i)) ≤
      ∑ j ∈ range T, if i < j ∧ j ≤ i + m then max (x - g j) 0 else 0 := by
  let F := fun j => if i < j ∧ j ≤ i + m then max (x - g j) 0 else 0
  have pos (j : ℕ) : 0 ≤ F j := by unfold F; split <;> simp
  calc
    _ ≤ ∑ k ∈ range d, F (i + 1 + k) := by
      apply sum_le_sum
      intro k hk
      have hkd := mem_range.mp hk
      rw [show k + 1 + i = i + 1 + k by omega]
      simpa only [F, ite_eq_left (show i < i + 1 + k ∧ i + 1 + k ≤ i + m by omega)] using
        le_max_left (x - g (i + 1 + k)) 0
    _ ≤ ∑ j ∈ range (i + 1 + d), F j := by
      rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun j _ => pos j)
    _ ≤ ∑ j ∈ range (T + (i + 1 + d)), F j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ => pos j
    _ = ∑ j ∈ range T, F j := by
      rw [sum_range_add, sum_eq_zero (s := range (i + 1 + d)) (by
        intro j _
        simp [F, hg _ (Nat.le_add_right T j), max_eq_right (sub_nonpos.mpr hx)]), add_zero]

theorem triangle (T : ℕ) (f g : ℕ → ℝ) (hf : ∀ i < T, 0 ≤ f i ∧ f i ≤ 1)
    (hg : ∀ i < T, 0 ≤ g i ∧ g i ≤ 1) (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (hm : a < m) :
    a * ((∑ i ∈ range T, f i) - ∑ i ∈ range T, g i) ≤
      (∑ i ∈ range T, ∑ j ∈ range T, if i < j ∧ j ≤ i + m then max (f i - g j) 0 else 0) +
        a^2/2 + 2*a := by
  let G := fun j => if j < T then g j else 1
  have hG (j : ℕ) : 0 ≤ G j ∧ G j ≤ 1 := by
    unfold G
    split
    · exact hg j ‹_›
    · simp
  have eqG : ∑ i ∈ range T, G i = ∑ i ∈ range T, g i :=
    sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  let D := (∑ i ∈ range T, f i) - ∑ i ∈ range T, g i
  let C := ∑ i ∈ range T, ∑ j ∈ range T, if i < j ∧ j ≤ i + m then max (f i - g j) 0 else 0
  have hC : 0 ≤ C := by
    apply sum_nonneg
    intro i _
    apply sum_nonneg
    intro j _
    split <;> simp
  have bound (d : ℕ) (hdm : d ≤ m) : (d : ℝ)*D - d*(d+1:ℝ)/2 ≤ C := by
    have hs : ∑ k ∈ range d, (D - ((k : ℝ) + 1)) = (d : ℝ)*D - d*(d+1:ℝ)/2 := by
      clear hdm
      induction d with
      | zero => simp
      | succ d ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [← hs]
    calc
      _ ≤ ∑ k ∈ range d, ∑ i ∈ range T, (f i - G (k + 1 + i)) := by
        apply sum_le_sum
        intro k _
        have ht := triShift T (k+1) G hG
        rw [eqG, Nat.cast_add, Nat.cast_one] at ht
        rw [sum_sub_distrib]
        unfold D
        linarith
      _ ≤ C := by
        rw [sum_comm]
        apply sum_le_sum
        intro i hi
        refine (triRow T d i m hdm G (f i) (hf i (mem_range.mp hi)).2
          (fun j hj => ite_eq_right (not_lt.mpr hj))).trans ?_
        apply sum_le_sum
        intro j hj
        simp [G, mem_range.mp hj]
  let d := ⌊a⌋₊ + 1
  have hd : a < (d : ℝ) := by simpa [d] using Nat.lt_floor_add_one a
  have hu : (d : ℝ) ≤ a + 1 := by
    unfold d
    push_cast
    linarith [Nat.floor_le ha]
  have hdm : d ≤ m := Nat.succ_le_of_lt ((Nat.floor_lt ha).mpr hm)
  change a * D ≤ C + a^2/2 + 2*a
  apply le_of_mul_le_mul_left _ (ha.trans_lt hd)
  linarith only [mul_le_mul_of_nonneg_left (bound d hdm) ha,
    mul_le_mul_of_nonneg_right hd.le hC,
    mul_le_mul_of_nonneg_left hu (mul_nonneg ha (ha.trans hd.le)),
    mul_nonneg ha (ha.trans hd.le)]

end Dike
