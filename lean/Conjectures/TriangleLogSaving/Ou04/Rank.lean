import Mathlib
import Conjectures.TriangleLogSaving.Ou04.Incidence
import Conjectures.TriangleLogSaving.Ou04.LeftInverse

/- For Ou04 we replace the seven additional rows and all associated
certificates. Strict positivity rules out properly nested and disjoint
bisecting cuts. We adapt arithmetic and cover verification from Oj04
under the Apache 2.0 license. Source and original notice follow.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f3ac0d6f02e17f7dd7ff39b0557c866a59188203/lean/Conjectures/TriangleLogSaving/Oj04 -/
/- Adapted from the Apache-2.0 Oh05 proofs by carl-joseph-lee,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c33fb4e14d98/lean/Conjectures/TriangleLogSaving/Oh05
Modified for Oj04: changed completion, incidence tables, linear algebra
and support certificates. The original proof structure is used with the
new row data and fresh kernel checks. -/


-- Rank
/-!
# A packed left inverse

Write W(i) for a base-65536 integer whose xth digit is B(x,i) + 128.
For the signed measurement matrix A, we prove B A = 4 Id. One packed
identity per column suffices. The digit bound proved by the mask check
ensures both sides of every identity are carry-free.
-/

namespace Seven
open Finset

namespace Rank

private def radix : ℕ := 2^16
private def rep : ℕ := (radix^171 - 1) / 65535
private def W (i : ℕ) := weights.getD i 0
private def digit (w x : ℕ) := w / radix^x % radix

private def maskCheck (i : ℕ) : Bool :=
  W i &&& (255 * rep) == W i

private def packedCheck (y : ℕ) : Bool :=
  let c := column y
  decide (c.length ≤ 7) &&
  (((List.range 176).map W).sum + (256 * c.length) * rep ==
   2 * (c.map W).sum + 22528 * rep + 4 * radix^y)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem allMasks : (List.range 176).all maskCheck = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem allPacked : (List.range 171).all packedCheck = true := by
  decide +kernel

private lemma digit_succ (w x : ℕ) :
    digit w (x+1) = digit (w / radix) x := by
  simp only [digit, pow_succ', Nat.div_div_eq_div_mul]

private lemma sum_digit {n w : ℕ} (hw : w < radix^n) :
    ∑ x ∈ range n, digit w x * radix^x = w := by
  induction n generalizing w with
  | zero =>
    simp only [pow_zero] at hw
    simp [show w = 0 by omega]
  | succ n ih =>
    rw [pow_succ'] at hw
    rw [sum_range_succ']
    simp only [digit_succ, pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one]
    rw [ih (Nat.div_lt_of_lt_mul hw), add_comm, mul_comm]
    simpa [digit] using Nat.mod_add_div w radix

private lemma digit_sum {n x : ℕ} {f : ℕ → ℕ}
    (hf : ∀ j ∈ range n, f j < radix) (hx : x ∈ range n) :
    digit (∑ j ∈ range n, f j * radix^j) x = f x := by
  induction n generalizing f x with
  | zero => simp at hx
  | succ n ih =>
    have h0 := hf 0 (by simp)
    have hs : ∀ j ∈ range n, f (j+1) < radix := fun j hj =>
      hf (j+1) (mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hj)))
    rw [sum_range_succ']
    simp only [pow_succ, ← mul_assoc, ← sum_mul, pow_zero, mul_one]
    rw [add_comm]
    cases x with
    | zero => simp only [digit, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
    | succ x =>
      rw [digit_succ, Nat.add_mul_div_right _ _ (show 0 < radix by decide),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih hs (mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hx)))

private lemma rep_eq_aux (n : ℕ) : (radix^n - 1) / 65535 = ∑ x ∈ range n, radix^x := by
  apply Nat.div_eq_of_eq_mul_left (by decide)
  have h := geom_sum_mul_add (65535 : ℕ) n
  rw [show (65535:ℕ) + 1 = radix by decide] at h
  exact Nat.sub_eq_of_eq_add h.symm

private lemma rep_eq : rep = ∑ x ∈ D, radix^x := rep_eq_aux 171

private lemma digit_mask {x : ℕ} (hx : x ∈ D) : digit (255 * rep) x = 255 := by
  rw [rep_eq, Finset.mul_sum]
  exact digit_sum (f := fun _ => 255) (fun _ _ => by decide) hx

private lemma mask_eq {i : ℕ} (hi : i ∈ I) : W i &&& (255 * rep) = W i := by
  exact eq_of_beq (List.all_eq_true.mp allMasks i (List.mem_range.mpr (mem_range.mp hi)))

private lemma weight_eq {i : ℕ} (hi : i ∈ I) :
    ∑ x ∈ D, digit (W i) x * radix^x = W i := by
  apply sum_digit
  have h : W i ≤ 255 * rep := (mask_eq hi).symm.trans_le Nat.and_le_right
  exact lt_of_le_of_lt h (by decide +kernel)

private lemma digit_le {i x : ℕ} (hi : i ∈ I) (hx : x ∈ D) :
    digit (W i) x ≤ 255 := by
  have h := congrArg (fun w => digit w x) (mask_eq hi)
  have hm : digit (W i &&& (255 * rep)) x = digit (W i) x &&& digit (255 * rep) x := by
    simp only [digit, radix, ← Nat.pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]
  rw [← h, hm, digit_mask hx]
  exact Nat.and_le_right

private def incidences (y : ℕ) : Finset ℕ := I.filter fun i => y ∈ row i

private lemma incidence_eq {y : ℕ} (hy : y ∈ D) :
    (column y).toFinset = incidences y := by
  ext i
  simp [incidences, mem_column hy]

private lemma packed {y : ℕ} (hy : y ∈ D) :
    (incidences y).card ≤ 7 ∧
    (∑ i ∈ I, W i) + (256 * (incidences y).card) * rep =
      2 * (∑ i ∈ incidences y, W i) + 22528 * rep + 4 * radix^y := by
  have h := List.all_eq_true.mp allPacked y (List.mem_range.mpr (mem_range.mp hy))
  simp only [packedCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rw [← List.sum_toFinset W List.nodup_range, List.toFinset_range,
    ← List.sum_toFinset W (column_nodup hy),
    ← List.toFinset_card_of_nodup (column_nodup hy), incidence_eq hy] at h
  exact h

private def coord (s : Finset ℕ) (x : ℕ) : ℕ := ∑ i ∈ s, digit (W i) x

private lemma coord_le {s : Finset ℕ} (hs : s ⊆ I) {x : ℕ} (hx : x ∈ D) :
    coord s x ≤ s.card * 255 := by
  simpa [coord, smul_eq_mul] using
    sum_le_card_nsmul s (fun i => digit (W i) x) 255 (fun _ hi => digit_le (hs hi) hx)

private lemma coord_sum {s : Finset ℕ} (hs : s ⊆ I) :
    ∑ x ∈ D, coord s x * radix^x = ∑ i ∈ s, W i := by
  simp only [coord, Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun _ hi => weight_eq (hs hi))

private def lhs (y x : ℕ) := coord I x + 256 * (incidences y).card
private def rhs (y x : ℕ) :=
  2 * coord (incidences y) x + 22528 + if x = y then 4 else 0

private lemma expanded {y : ℕ} (hy : y ∈ D) :
    ∑ x ∈ D, lhs y x * radix^x = ∑ x ∈ D, rhs y x * radix^x := by
  have hs : incidences y ⊆ I := filter_subset _ _
  simp only [lhs, rhs, add_mul, sum_add_distrib]
  rw [coord_sum (Subset.refl I), ← Finset.mul_sum, ← rep_eq]
  simp only [mul_assoc 2, ← Finset.mul_sum, coord_sum hs, ← rep_eq, ite_mul,
    zero_mul, sum_ite_eq', hy, ite_true]
  exact (packed hy).2

private lemma inverse_nat {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    coord I x + 256 * (incidences y).card =
      2 * coord (incidences y) x + 22528 + if x = y then 4 else 0 := by
  have hc := (packed hy).1
  have hl : ∀ j ∈ D, lhs y j < radix := by
    intro j hj
    have hj' := coord_le (Subset.refl I) hj
    rw [show I.card = 176 by simp [I]] at hj'
    unfold lhs
    change _ < 65536
    omega
  have hr : ∀ j ∈ D, rhs y j < radix := by
    intro j hj
    have hj' := coord_le (s := incidences y) (filter_subset _ _) hj
    unfold rhs
    change _ < 65536
    split <;> omega
  exact (digit_sum hl hx).symm.trans
    ((congrArg (fun w => digit w x) (expanded hy)).trans (digit_sum hr hx))

private noncomputable def coeff (x i : ℕ) : ℝ := (digit (W i) x : ℝ) - 128

private lemma coeff_sum (s : Finset ℕ) (x : ℕ) :
    ∑ i ∈ s, coeff x i = (coord s x : ℝ) - (s.card : ℝ) * 128 := by
  simp [coeff, coord, sum_sub_distrib]

private lemma inverse_real {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) :
    (∑ i ∈ I, if y ∈ row i then -coeff x i else coeff x i) =
      if x = y then (4 : ℝ) else 0 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (inverse_nat hx hy)
  push_cast at h
  have hs (i : ℕ) : (if y ∈ row i then -coeff x i else coeff x i) =
      coeff x i - 2 * (if y ∈ row i then coeff x i else 0) := by
    split <;> ring
  simp only [hs, sum_sub_distrib, ← mul_sum, ← sum_filter]
  rw [coeff_sum, coeff_sum, show I.card = 176 by simp [I]]
  unfold incidences at h
  linear_combination h

private lemma recover (d : ℕ → ℝ) {x : ℕ} (hx : x ∈ D) :
    ∑ i ∈ I, coeff x i * lin d i = 4 * d x := by
  simp only [lin, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ y ∈ D, (∑ i ∈ I, if y ∈ row i then -coeff x i else coeff x i) * d y := by
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp
    _ = ∑ y ∈ D, (if x = y then (4 : ℝ) else 0) * d y := by
      refine sum_congr rfl fun y hy => ?_
      rw [inverse_real hx hy]
    _ = _ := by simp [ite_mul, hx]

end Rank

theorem full_rank {d : ℕ → ℝ} (h : ∀ i ∈ I, lin d i = 0) : ∀ x ∈ D, d x = 0 := by
  intro x hx
  have hr := Rank.recover d hx
  rw [sum_eq_zero (fun i hi => by rw [h i hi, mul_zero])] at hr
  exact (mul_eq_zero.mp hr.symm).resolve_left (by norm_num)

end Seven
