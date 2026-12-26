import Mathlib
import Conjectures.TriangleLogSaving.Oj04.Incidence
import Conjectures.TriangleLogSaving.Oj04.LeftInverse
import Conjectures.TriangleLogSaving.Oj04.Frames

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

namespace Summit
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

end Summit

-- Separation
namespace Summit
open Finset

/- Each block is written least significant first. The leading bit is reserved
   for the carry from adding the low-bit mask within that block. -/
private def summitLanes (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * 2 ^ (64 * i)

private theorem summitLanes_step (n : ℕ) (f : ℕ → ℕ) :
    summitLanes (n+1) f = f 0 + 2^64 * summitLanes n (fun i => f (i+1)) := by
  unfold summitLanes
  rw [sum_range_succ', mul_sum]
  simp only [mul_zero, pow_zero, mul_one]
  rw [add_comm]
  refine congrArg (fun z => f 0 + z) ?_
  apply sum_congr rfl
  intro i _
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  ring

private theorem summitLanes_modAnd (x y : ℕ) :
    (x &&& y) % 2^64 = ((x % 2^64) &&& (y % 2^64)) := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_and]
  cases decide (k < 64) <;> simp

private theorem summitLanes_divAnd (x y : ℕ) :
    (x &&& y) / 2^64 = ((x / 2^64) &&& (y / 2^64)) := by
  simp only [← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_shiftRight, Nat.testBit_and]

private theorem summitLanes_andStep (a b x y : ℕ) (ha : a < 2^64) (hb : b < 2^64) :
    ((a + 2^64 * x) &&& (b + 2^64 * y)) = (a &&& b) + 2^64 * (x &&& y) := by
  let u := (a + 2^64 * x) &&& (b + 2^64 * y)
  have hlo : u % 2^64 = (a &&& b) := by
    unfold u
    rw [summitLanes_modAnd, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hhi : u / 2^64 = (x &&& y) := by
    unfold u
    rw [summitLanes_divAnd, Nat.add_mul_div_left _ _ (by decide),
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
      zero_add, zero_add]
  exact (Nat.mod_add_div u (2^64)).symm.trans (by rw [hlo, hhi])

private theorem summitLanes_and (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^64) :
    (summitLanes n f &&& summitLanes n (fun _ => 2^63-1)) =
      summitLanes n (fun i => f i &&& (2^63-1)) := by
  induction n generalizing f with
  | zero => simp [summitLanes]
  | succ n ih =>
    rw [summitLanes_step, summitLanes_step, summitLanes_step,
      summitLanes_andStep _ _ _ _ (hf 0 (by omega)) (by decide)]
    rw [ih (fun i => f (i+1)) (fun i hi => hf (i+1) (by omega))]

private theorem summitLanes_bit (n i : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j < 2^64)
    (hi : i < n) :
    (summitLanes n f).testBit (64*i+63) = (f i).testBit 63 := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [summitLanes_step]
    have h0 := hf 0 (by omega)
    cases i with
    | zero =>
      have hm : (f 0 + 2^64 * summitLanes n (fun i => f (i+1))) % 2^64 = f 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      simpa only [Nat.testBit_mod_two_pow, show decide (63 < 64) = true by decide,
        Bool.true_and, Nat.mul_zero, Nat.zero_add] using
        congrArg (fun z : ℕ => z.testBit 63) hm
    | succ i =>
      rw [show 64*(i+1)+63 = 64+(64*i+63) by omega, ← Nat.testBit_shiftRight,
        Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih i (fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) (by omega)

private theorem summitLanes_const (n c : ℕ) :
    c * (∑ i ∈ range n, (2 : ℕ) ^ (64*i)) = summitLanes n (fun _ => c) := by
  rw [summitLanes, mul_sum]

private theorem summitLanes_lowAdd (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2^64) :
    (summitLanes n f &&& summitLanes n (fun _ => 2^63-1)) +
        summitLanes n (fun _ => 2^63-1) =
      summitLanes n (fun i => (f i &&& (2^63-1)) + (2^63-1)) := by
  rw [summitLanes_and n f hf]
  unfold summitLanes
  simp only [add_mul, sum_add_distrib]

private theorem summitLanes_encode (n : ℕ) (d : ℕ → ℤ)
    (hd : ∀ i < n, |d i| < (2:ℤ)^63) :
    ((↑(summitLanes n (fun _ => 2^63)) : ℤ) +
      ∑ i ∈ range n, d i * 2^(64*i)).toNat =
    summitLanes n (fun i => ((2:ℤ)^63 + d i).toNat) := by
  have he :
      (↑(summitLanes n (fun _ => 2^63)) : ℤ) +
        (∑ i ∈ range n, d i * 2^(64*i)) =
      ↑(summitLanes n (fun i => ((2:ℤ)^63 + d i).toNat)) := by
    unfold summitLanes
    rw [Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hb := abs_lt.mp (hd i (mem_range.mp hi))
    have hn : (0 : ℤ) ≤ 2^63 + d i := by omega
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.toNat_of_nonneg hn, add_mul]
  rw [he, Int.toNat_natCast]

/-- An unmarked lane of the nonzero test cannot represent a zero integer.
The supplied constants may be evaluated separately from the lane sums. -/
theorem packed_nonzero {n : ℕ} (d : ℕ → ℤ) (R M T X E : ℕ)
    (hR : R = ∑ i ∈ range n, 2^(64*i))
    (hM : M = (2^63-1)*R)
    (hT : T = 2^63*R)
    (hX : X = ((T:ℤ) + ∑ i ∈ range n, d i * 2^(64*i)).toNat)
    (hd : ∀ i < n, |d i| < (2:ℤ)^63)
    (hc : ((((X &&& M) + M) ||| E) &&& T) = T) :
    ∀ i < n, E.testBit (64*i+63) = false → d i ≠ 0 := by
  let f := fun i => ((2:ℤ)^63 + d i).toNat
  have hf : ∀ i < n, f i < 2^64 := by
    intro i hi
    have hb := abs_lt.mp (hd i hi)
    dsimp only [f]
    omega
  have hM' : M = summitLanes n (fun _ => 2^63-1) := by
    rw [hM, hR, summitLanes_const]
  have hT' : T = summitLanes n (fun _ => 2^63) := by
    rw [hT, hR, summitLanes_const]
  have hX' : X = summitLanes n f := by
    rw [hX, hT', summitLanes_encode n d hd]
  intro i hi he hz
  have htop : T.testBit (64*i+63) = true := by
    rw [hT', summitLanes_bit n i _ (fun _ _ => by decide) hi]
    decide
  have hlow : ((X &&& M) + M).testBit (64*i+63) = false := by
    have hbound : ∀ j < n, (f j &&& (2^63-1)) + (2^63-1) < 2^64 := by
      intro j _
      have h : (f j &&& (2^63-1)) ≤ 2^63-1 := Nat.and_le_right
      omega
    rw [hX', hM', summitLanes_lowAdd n f hf, summitLanes_bit n i _ hbound hi]
    dsimp only [f]
    rw [hz]
    decide
  have hbit := congrArg (fun z : ℕ => z.testBit (64*i+63)) hc
  simp only [Nat.testBit_and, Nat.testBit_or, htop, hlow, he] at hbit
  contradiction

end Summit

namespace Summit
open Finset

/-- The lane multiplier can be supplied as a single closed quotient. -/
theorem packed_R (n : ℕ) :
    (2^(64*n)-1)/(2^64-1) = ∑ i ∈ range n, (2:ℕ)^(64*i) := by
  symm
  apply Nat.eq_div_of_mul_eq_left (by decide)
  have h := geom_sum_mul_add ((2:ℕ)^64-1) n
  rw [Nat.sub_add_cancel (by decide : 1 ≤ (2:ℕ)^64)] at h
  simp only [← pow_mul] at h
  exact Nat.eq_sub_of_add_eq h

end Summit

namespace Summit.Gale
open Finset

/-- Evaluate a signed sum in base 2^64 by Horner's rule. -/
private def horner (k : Fin 5) : List V → ℤ
| [] => 0
| a :: xs => a.get k + 2^64 * horner k xs

private theorem horner_spec (k : Fin 5) (xs : List V) :
    horner k xs = ∑ i ∈ range xs.length, (xs.getD i zeroV).get k * (2:ℤ)^(64*i) := by
  induction xs with
  | nil => simp [horner]
  | cons a ys ih =>
    rw [horner,ih,List.length_cons,sum_range_succ',mul_sum]
    simp only [List.getD_cons_succ,List.getD_cons_zero,mul_zero,pow_zero,mul_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [Nat.mul_succ,pow_add]
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem packaged : ∀ k : Fin 5, packed.get k = horner k vectors := by decide +kernel

set_option maxRecDepth 4096 in
private theorem pack_get (k : Fin 5) :
    packed.get k = ∑ i ∈ I, (g i).get k * (2:ℤ)^(64*i) := by
  have hlen : vectors.length = 176 := by decide +kernel
  rw [packaged,horner_spec,hlen]
  rfl

private theorem dot_sum (n v : V) : dot n v = ∑ k, n.get k * v.get k := by
  simp only [Fin.sum_univ_succ,Fintype.sum_empty,add_zero]
  change dot n v = n.u0 * v.u0 + (n.u1 * v.u1 + (n.u2 * v.u2 + (n.u3 * v.u3 + n.u4 * v.u4)))
  simp only [dot,add_assoc]

private theorem dot_packed (n : V) :
    dot n packed = ∑ i ∈ I, dot n (g i) * (2:ℤ)^(64*i) := by
  simp only [dot_sum,pack_get,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

private theorem scalar (v : V) {t : ℕ} (s : small v t = true) (i : Fin 5) :
    |v.get i| ≤ (t : ℤ) := by
  rw [← Int.natCast_natAbs]
  apply Int.ofNat_le.mpr
  simp only [small,Bool.and_eq_true,decide_eq_true_eq] at s
  fin_cases i
  · exact s.1.1.1.1.le
  · exact s.1.1.1.2.le
  · exact s.1.1.2.le
  · exact s.1.2.le
  · exact s.2.le

set_option maxRecDepth 8192 in
private theorem points : ∀ i ∈ I, small (g i) (2^7) = true := by decide +kernel

private theorem fits (n : V) (s : small n (2^40) = true) {i : ℕ} (hi : i ∈ I) :
    |dot n (g i)| < (2:ℤ)^63 := by
  rw [dot_sum]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have ub (k : Fin 5) : |n.get k * (g i).get k| ≤ ((2^40:ℕ):ℤ) * ((2^7:ℕ):ℤ) := by
    rw [abs_mul]
    exact mul_le_mul (scalar n s k) (scalar _ (points _ hi) k) (abs_nonneg _) (by positivity)
  refine (sum_le_sum (fun k _ => ub k)).trans_lt ?_
  norm_num

def unused (a : Slot) (i : ℕ) := a.1 = a.2 → a.1 ≠ i

private theorem exc_zero {a : Slot} {i : ℕ} (h : unused a i) :
    (exc a).testBit (64*i+63) = false := by
  unfold exc
  split
  next ha =>
    rw [Nat.testBit_two_pow,decide_eq_false_iff_not]
    exact fun e => h ha (by omega)
  simp

/-- If the erased label is outside the singleton slots, the cofactor
normal separates it from the four columns chosen in the frame. -/
theorem detected {a b c d : Slot} (h : screen a b c d = true)
    {i : ℕ} (hi : i ∈ I) (ha : unused a i) (hb : unused b i)
    (hc : unused c i) (hd : unused d i) :
    dot (normal (col a) (col b) (col c) (col d)) (g i) ≠ 0 := by
  unfold screen at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hs,h⟩ := h
  let n := normal (col a) (col b) (col c) (col d)
  apply packed_nonzero (n := 176) (fun i => dot n (g i)) laneR laneM laneT
    ((laneT:ℤ) + dot n packed).toNat (exc a ||| exc b ||| exc c ||| exc d)
    (packed_R _) rfl rfl ?_ (fun _ ht => fits n hs (mem_range.mpr ht)) (eq_of_beq h)
    i (mem_range.mp hi)
  · simp only [Nat.testBit_or,exc_zero ha,exc_zero hb,exc_zero hc,exc_zero hd]
    rfl
  · rw [dot_packed]
    rfl

end Summit.Gale

namespace Summit.Gale
open Finset
open scoped Classical

private theorem spare (a b c d : Slot) :
    ∃ i ∈ I, unused a i ∧ unused b i ∧ unused c i ∧ unused d i := by
  have hn : ¬ I ⊆ {a.1,b.1,c.1,d.1} := by
    intro hk
    have hh := card_le_card hk
    have hi : I.card = 176 := card_range _
    have s := card_insert_le a.1 ({b.1,c.1,d.1} : Finset ℕ)
    have t := card_insert_le b.1 ({c.1,d.1} : Finset ℕ)
    have u := card_insert_le c.1 ({d.1} : Finset ℕ)
    rw [card_singleton] at u
    omega
  obtain ⟨i,hi,hs⟩ := not_subset.mp hn
  simp only [mem_insert,mem_singleton,not_or] at hs
  exact ⟨i,hi,fun _ => Ne.symm hs.1,fun _ => Ne.symm hs.2.1,fun _ => Ne.symm hs.2.2.1,
    fun _ => Ne.symm hs.2.2.2⟩

theorem free {a b c d : Slot} (ok : screen a b c d = true)
    {r s t u : ℝ} (eq : ∀ k, r * ((col a).get k : ℝ) + s * ((col b).get k : ℝ) +
      t * ((col c).get k : ℝ) + u * ((col d).get k : ℝ) = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 := by
  obtain ⟨i,hi,ha,hb,hc,hd⟩ := spare a b c d
  obtain ⟨hr,hs,ht,hu,_⟩ := independent (r := r) (s := s) (t := t) (u := u) (z := 0)
    (detected ok hi ha hb hc hd) (fun k => by rw [zero_mul,add_zero,eq k])
  exact ⟨hr,hs,ht,hu⟩

private theorem coincides {a : Slot} {e : ℕ} (hu : ¬ unused a e) : col a = g e := by
  unfold unused at hu
  push Not at hu
  rw [col, ite_eq_left hu.1, hu.2]

/-- If the erased column is already a singleton slot, its un-erased
coefficient is zero. Combine the two copies and use four-way independence.
Otherwise the five columns are independent. -/
theorem eliminate {a b c d : Slot} (ok : screen a b c d = true) {e : ℕ} (he : e ∈ I)
    {r s t u z : ℝ} (ha : ¬ unused a e → r = 0) (hb : ¬ unused b e → s = 0)
    (hc : ¬ unused c e → t = 0) (hd : ¬ unused d e → u = 0)
    (eq : ∀ k, r * ((col a).get k : ℝ) + s * ((col b).get k : ℝ) +
      t * ((col c).get k : ℝ) + u * ((col d).get k : ℝ) + z * ((g e).get k : ℝ) = 0) :
    r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 ∧ z = 0 := by
  by_cases ha' : unused a e
  case neg =>
    have h0 := ha ha'
    rw [←coincides ha'] at eq
    obtain ⟨pr,ps,pt,pu⟩ := free (r := r+z) (s := s) (t := t) (u := u) ok
      (fun k => by rw [add_mul]; linarith only [eq k])
    exact ⟨h0,ps,pt,pu,by linarith only [h0,pr]⟩
  by_cases hb' : unused b e
  case neg =>
    have h0 := hb hb'
    rw [←coincides hb'] at eq
    obtain ⟨pr,ps,pt,pu⟩ := free (r := r) (s := s+z) (t := t) (u := u) ok
      (fun k => by rw [add_mul]; linarith only [eq k])
    exact ⟨pr,h0,pt,pu,by linarith only [h0,ps]⟩
  by_cases hc' : unused c e
  case neg =>
    have h0 := hc hc'
    rw [←coincides hc'] at eq
    obtain ⟨pr,ps,pt,pu⟩ := free (r := r) (s := s) (t := t+z) (u := u) ok
      (fun k => by rw [add_mul]; linarith only [eq k])
    exact ⟨pr,ps,h0,pu,by linarith only [h0,pt]⟩
  by_cases hd' : unused d e
  case neg =>
    have h0 := hd hd'
    rw [←coincides hd'] at eq
    obtain ⟨pr,ps,pt,pu⟩ := free (r := r) (s := s) (t := t) (u := u+z) ok
      (fun k => by rw [add_mul]; linarith only [eq k])
    exact ⟨pr,ps,pt,h0,by linarith only [h0,pu]⟩
  exact independent (detected ok he ha' hb' hc' hd') eq

end Summit.Gale

/-!
Each Gale coordinate sums over an incident column to half of its total.
This verifies the five linear relations on the signed readings.
-/

namespace Summit.Gale
open Finset

private def balanceCheck (k : Fin 5) : Bool :=
  let f := fun i => (g i).get k
  let total := ((List.range 176).map f).sum
  (List.range 171).all fun x => total == 2 * ((column x).map f).sum

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem balanceTest (k : Fin 5) : balanceCheck k = true := by
  fin_cases k <;> decide +kernel

private lemma column_balance_int (k : Fin 5) {x : ℕ} (hx : x ∈ D) :
    (∑ i ∈ I, (g i).get k) = 2 * ∑ i ∈ I with x ∈ row i, (g i).get k := by
  have hc : I.filter (fun i => x ∈ row i) = (column x).toFinset := by
    ext i
    simp [mem_column hx]
  rw [hc, List.sum_toFinset _ (column_nodup hx)]
  unfold I
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  exact eq_of_beq (List.all_eq_true.mp (balanceTest k) x (List.mem_range.mpr (mem_range.mp hx)))

private lemma column_balance (k : Fin 5) {x : ℕ} (hx : x ∈ D) (a : ℝ) :
    ∑ i ∈ I, (if x ∈ row i then -a else a) * ((g i).get k : ℝ) = 0 := by
  have hr : (∑ i ∈ I, ((g i).get k : ℝ)) =
      2 * ∑ i ∈ I with x ∈ row i, ((g i).get k : ℝ) := by
    exact_mod_cast column_balance_int k hx
  have hs (i : ℕ) : (if x ∈ row i then -a else a) * ((g i).get k : ℝ) =
      a * ((g i).get k : ℝ) - (a * 2) * (if x ∈ row i then ((g i).get k : ℝ) else 0) := by
    split <;> ring
  simp only [hs, sum_sub_distrib, ← mul_sum, ← sum_filter]
  rw [hr]
  ring

theorem balance (d : ℕ → ℝ) (k : Fin 5) :
    ∑ i ∈ I, lin d i * ((g i).get k : ℝ) = 0 := by
  simp only [lin, sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun x hx => column_balance k hx (d x)

end Summit.Gale

namespace Summit.Gale
open Finset
open scoped Classical

noncomputable def drop (e : ℕ) (d : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = e then 0 else lin d i

variable {e : ℕ} {m d : ℕ → ℝ}

private theorem active_iff {i : ℕ} (hi : i ∈ I) :
    drop e d i ≠ 0 ↔ i ∈ active e d := by
  by_cases he : i = e <;> simp [drop,mem_active,he,hi]

/-- One slot contributes a single column. If both labels are active,
nested bisection gives equal coefficients, so we take their column sum. -/
private theorem compress (h : Scene e m d) {s : Slot} (hs : admissible s) :
    ∃ u ∈ choices s, ∃ r : ℝ, (¬ unused u e → r = 0) ∧
      (r = 0 → ∀ i ∈ sides s, drop e d i = 0) ∧
      ∀ k, (∑ i ∈ sides s, drop e d i * ((g i).get k : ℝ)) = r * ((col u).get k : ℝ) := by
  have clear (i : ℕ) : ¬ unused (i,i) e → drop e d i = 0 := by
    simp [unused,drop]
    exact fun h hn => (hn h).elim
  obtain ⟨i,j⟩ := s
  by_cases hij : i = j
  · subst j
    refine ⟨(i,i),by simp [choices],drop e d i,clear i,?_,?_⟩
    · intro hz
      simp [sides,hz]
    intro k
    simp [sides,col]
  have form (k : Fin 5) :
      (∑ x ∈ sides (i,j), drop e d x * ((g x).get k : ℝ)) =
        drop e d i * ((g i).get k : ℝ) + drop e d j * ((g j).get k : ℝ) := by
    simp [sides,hij]
  by_cases h₁ : drop e d i = 0
  · refine ⟨(j,j),by simp [choices,hij],drop e d j,clear j,?_,?_⟩
    · intro hz
      simp [sides,h₁,hz]
    intro k
    rw [form,h₁]
    simp [col]
  by_cases h₂ : drop e d j = 0
  · refine ⟨(i,i),by simp [choices,hij],drop e d i,clear i,?_,?_⟩
    · intro hz
      simp [sides,h₂,hz]
    intro k
    rw [form,h₂]
    simp [col]
  obtain ⟨hi,hj,hij'⟩ := hs
  have ai := (active_iff hi).mp h₁
  have aj := (active_iff hj).mp h₂
  have same : drop e d i = drop e d j := by
    have nie := (mem_erase.mp (mem_active.mp ai).1).1
    have nje := (mem_erase.mp (mem_active.mp aj).1).1
    simp only [drop,nie,nje,↓reduceIte]
    exact h.tied ai aj hij'
  refine ⟨(i,j),by simp [choices,hij],drop e d i,?_,fun hz => (h₁ hz).elim,?_⟩
  · exact fun hn => (hn (fun eq => (hij eq).elim)).elim
  intro k
  rw [form,same]
  simp [col,hij,V.plus_get,mul_add]

private theorem restored (he : e ∈ I) (d : ℕ → ℝ) (k : Fin 5) :
    (∑ i ∈ I, drop e d i * ((g i).get k : ℝ)) + lin d e * ((g e).get k : ℝ) = 0 := by
  have t : (∑ i ∈ I, if i = e then lin d i * ((g i).get k : ℝ) else 0) =
      lin d e * ((g e).get k : ℝ) := by simp [he]
  rw [←t,←sum_add_distrib]
  refine Eq.trans ?_ (balance d k)
  apply sum_congr rfl
  intro i _
  by_cases h : i = e <;> simp [drop,h]

theorem projected (he : e ∈ I) (h : Scene e m d) {f : Frame}
    (hs : active e d ⊆ f.foot) (hf : f.Valid) (pass : eval f = true) :
    ∀ i ∈ I, lin d i = 0 := by
  obtain ⟨ha,hb,hc,hd,ab,bc,cd⟩ := hf
  obtain ⟨a,hA,r,ea,za,ta⟩ := compress h ha
  obtain ⟨b,hB,s,eb,zb,tb⟩ := compress h hb
  obtain ⟨c,hC,t,ec,zc,tc⟩ := compress h hc
  obtain ⟨v,hV,u,ed,zd,td⟩ := compress h hd
  simp only [eval,List.all_eq_true] at pass
  have valid (q : Slot) (hq : admissible q) : sides q ⊆ I :=
    insert_subset hq.1 (singleton_subset_iff.mpr hq.2.1)
  have hi : f.foot ⊆ I := union_subset
    (union_subset (union_subset (valid _ ha) (valid _ hb)) (valid _ hc)) (valid _ hd)
  have z (i : ℕ) (hi' : i ∈ I) (ho : i ∉ f.foot) : drop e d i = 0 := by
    by_contra hn
    exact ho (hs ((active_iff hi').mp hn))
  obtain ⟨hr,hss,ht,hu,hz⟩ := eliminate (z := lin d e) (pass a hA b hB c hC v hV)
    he ea eb ec ed (fun k => by
      have src := restored he d k
      have ht' : ∑ i ∈ f.foot, drop e d i * ((g i).get k : ℝ) =
          ∑ i ∈ I, drop e d i * ((g i).get k : ℝ) :=
        sum_subset hi fun i hi' ho => by rw [z i hi' ho, zero_mul]
      rw [← ht', Frame.foot, sum_union cd, sum_union bc, sum_union ab, ta, tb, tc, td] at src
      exact src)
  intro i hi'
  by_cases eq : i = e
  · exact eq.symm ▸ hz
  have keep : drop e d i = lin d i := by simp [drop,eq]
  rw [←keep]
  by_cases hm : i ∈ f.foot
  · simp only [Frame.foot,mem_union] at hm
    rcases hm with ((h'|h')|h')|h'
    · exact za hr i h'
    · exact zb hss i h'
    · exact zc ht i h'
    exact zd hu i h'
  exact z i hi' hm

end Summit.Gale

-- Coverage
/-!
The i-th neighborhood mask includes every row that meets row i.
The low byte of a decision word selects a label, or 255 for a leaf.
The high part gives the second branch address or the leaf's frame index.
There are one hundred 24-bit words per block.
-/
namespace Summit.Cover

def neighbors : List ℕ := [
  47888995605424288275574979849251023838432674600435201,
  34792119313768987312088492815026275015928435777207810,
  22436927450397651722065822114133060107360740988419588,
  95029571734855529845815771775963963788554037106834952,
  19467201826103856857702039880513870285351837455148592,
  13494077444173158881829245013822707650880978592667696,
  5843999482255763387849862896985357005325581942336,
  61173937688223031696435054217673851460581483043880576,
  89747892578623650714597535247787187422847565790445312,
  47887471306325822845314576807636301694211869340599263,
  94657670323301874600631798163397446985451640278746591,
  95687390910084300887868807214647392732653560188897775,
  47092138955435660209621001005421368169031566718931439,
  1233142013330181235568830291107391209464966963679,
  19455509796165318517651640682659212391973730177278430,
  28636297707103720242601336059482784774106164003295,
  1451088438166071242570743605884224515237499807531503,
  65802649719216520413129591064152623799419511351673327,
  11974081483133128081200407068962427618474646093414399,
  12017973635502178410409511218971351980334427010744319,
  1449826026430349136181341964108465571453118868348927,
  46393953602756092457275350820669971609040741783035903,
  47890485696614241394238595258247948137325391778136063,
  5887572679663430567109694225152117225445112830,
  45002904977696987944680379071447306674871984127,
  135155691098015810659048805968944066375966719,
  730750818670768371084982079849756738069297635346,
  174245839511453051947214259918030019502610,
  91343852673463799308668765508142296161086373908,
  44602170961805229364800189129723560996145172,
  2993429384854268125234116165031422149877051924236899,
  11417981552281503014745614738826417576542738466,
  748288838314102858854128511277663655278713917997092,
  348619284920642660620053120525833076802084,
  93536104789220322060900946601775035083960228053060,
  174905136597362370220174548220117872869956,
  748288838313422626427285580579705132015808695894081,
  4384505435400822812843719759374179240754593563207,
  91343852354449080320288956011228602517615304834,
  5986310706507383669874276214469386863739765453250690,
  47937253704453616381694860405552019496621416090042497,
  47890485674359772354535966686211848486689022683513985,
  365375414777243600285936623593064487016422711560,
  178407322717712668886139599679629813268621576,
  5986310706681602924825813568099143047568541584728577,
  707787323195552004003819183510854442164745,
  188396695437186704299693747967333569108755886144,
  24397015460699748542422810458941967934771705925,
  2923092477642599958899935808305657477183910201408,
  713624186635346861467606448100199425980254276,
  2993155375554434375011769678938665900281411077686528,
  2788954279284011646545818285888471982687496,
  187072387984317161775056790873430421213650330093696,
  89202981458736490458600809556148512568150145,
  11972621414408553280832750095957772943105117520954624,
  47890485657655991194813940445492747585166516642940168,
  1496577676975293731967614255287969626310587692679936,
  87112369008509983203866172163256047698689,
  23406862160377742049355889898972584927805508816928,
  5708991111106206445171607342037279105762856996,
  11692013142206024767501171816791480287148177359408,
  1464356132716314837965801404658640774442523299888,
  366089033179078709491450351177630560537465358400,
  730750818835592642562311648103663871599141224516,
  748289195125345470610256898922284608669842695850112,
  46768052394673963974248149262842240513068921585796,
  374144508359691941182635883318462904554249287436416,
  187072209578356902758067443503778491251904178356353,
  46768052438145036348398037971118450095794248876800,
  93536104794622304635770844710141550692426050568456,
  5986310712082564652594948860193366591534942342104080,
  11972621413020201223795321165030746265602459953020952,
  23945242828817106561665500191929712877572452943791360,
  2993155353253689259557896273974356780191900086960385,
  1461501637341536742169964216367911270711374151683,
  5708990773482295515803032292003389101851054083,
  374144419157051429427064255865505418817093504139270,
  43598678261745240857918462754938305970694,
  11972621413014758035152581935434357765539431559856131,
  1393796741061663420367160869727377014522883,
  45671927527720183877622631653341117978845143052,
  1496577676637733623982043303159079258409379033014284,
  1496577676626844754394072756323067760479107561947141,
  2787594479044323692114947523263655569392645,
  2923003274704341132272545001804829367578678296588,
  2854495470482511492409216244084144331110256652,
  182687704667027478773585175783353289789782949897,
  44601490563214745988299678024422144612567049,
  48526421552002635956910177990746869843204772416,
  1427247698022871865126404490528758583695249986,
  102761833874829111439910409918219790644272174144,
  22835963125830653965763703561970029673297482820,
  730751515563738913198670869820762093388086642304,
  87197356523505336542961167717689427232388,
  47984021762423390910096095634246819367758862790692096,
  47890485663212121681899083098044613819522427629079816,
  365375757781869456829592282217461777825297339008,
  696898619761318603889502214984807032558209,
  748288839010320581575319345473899274135221291717376,
  179669089735206246658832964775096147251976,
  11972621413101868991860149348059099084728422166168112,
  1496579103874537294204257278788127949827301418733616,
  187072209665470517933035282268792686450573028229888,
  6360455527429567717464440704587725315245188339600140,
  182687878890934789143182708292345654364070544000,
  730750818665617673448544341797265757552256024705,
  374144419330935719167052725712436297124351072404224,
  187072209600133645256400635493160246478959548170504,
  1496577687777217188479440500444613128801323741873200,
  11972627122005527530737666043730948475351412987924528,
  753586781748750711421418892990054829882338480192,
  45671926169253066408078883888912856357056839746,
  1461546238821315556340543508635713907867934820416,
  23384026197379532859879767543809257557841853055044,
  11972667129542413756009588600252180968528442604980352,
  365375409333120344112169855078839072635006288001,
  15065206344830214722283449997629099531722219436514817,
  1871464310579049972602341576502833492870638505237505,
  760346428225007691270689552047719673704704330632705,
  35967740932040189493873408618266240721254868819320321,
  12183169709097736882568448835872899967700803614871041,
  25646482292054930860330837681428416436353616874085146,
  6057195018917488163693594459951411363998980986665986,
  24040435274415281441137806676853055813453143229636098,
  3192013777240249556036778466165524825606909031366146,
  6082793007389823095683692411719251601080463792904708,
  70337799285094070011393721970278604911970084559364,
  12160425912511815714447399077200456021822733765352964,
  3368859042605716729440512890057935054141599267003908,
  754511688605202112503106404654903201749358794841604,
  6009752004155746049304832130195119640213669977800200,
  3368784121251021665960210615991816552296044601939464,
  12072368922243005118357500114992122472242191844402696,
  1555134886267749402466841144366574003939675480022536,
  72023531800938007609726387480276134412351453250588168,
  24003794235440463447438380080026208668670287608021789,
  12161155124320365539370808944912831184837792094487325,
  6360637813549126785105287670193280706610125832717199,
  1613863183372641260252788790948296162165956777083791,
  3748020949643231130059293532764147123120879559246735,
  12020850968451702561395362138450648631553411750823181,
  23956934841917137511354741777677097831082546135827723,
  65946242260651979801379673366504559421559932230305053,
  13492628798918162590086582363223730885159703571858459,
  3186256279392405548264592247664401929434721867793679,
  12020896683575019563773698039237258131907847330203847,
  12349780268512503475914945525418079297425573710399693,
  1695524765415924527048439503371157399525097167653007,
  6741176659022533576570162675804023025682323693373581,
  23968992941260339182668805709604529438979718571100231,
  1590115208663890622140219421904226835534557627289639,
  24133825063666858893787064658265349897737615213072487,
  11984501822820073093187934968502158226156408565141614,
  6366403894049340434985679949064216073728294169350223,
  3017292966235497165518913585247703170951525515923564,
  11972669995189535599252861219517548793355660452740299,
  102851091663681184129436860155416140356149099087,
  188597576464914393405354238369238040775976361671,
  366094962939978519218157334037834832220749377229,
  753944312523907831778142008892895083183292660431,
  1464402218188753057687861520571021078196686200430,
  11975544511067628805426004899912708209661385980283973,
  5857804346559745963856783630151166117955347422735,
  11697903337442222364739965652140611995167864921627,
  23407587284498694605635606515050585726811864866351,
  46768098444412096176989564956105883333373849702159,
  93537537966003706151949615199027793309372135970575,
  187075264889533526322852619152958172811266851282831,
  374155926518520868272263605476963590644261383773069,
  748289195822924655105496607901190943719032362306437,
  1496579293790212486115806952517040260503352950021947,
  2993178212217499849850919326078991907805586715189007,
  5986322487051663030313161299970605036347460700626463,
  11975595949222911634630773106870009823275557011218365,
  23945246397001686497907978764236825182945587016769291,
  47890485657655991194813999866614633265408611826404744]

def instructions : List ℕ := [
  466081851589971790540949390016588387851793663224249637380594003223013881170745448626404599645161375924382350166213912217785250029733015879098718306333349801755033160664992937527151777368980738548744712619852782564078755762986366779373047990768041915844172641069011693207831004547879741576562472491990600778761159871749318854865621167096817352868172576238829856675594011676004952986126900886618079618187771376432338294099350872488642306555854752857108144500584232934858439533725960492146149028348626996526939306472471005195129803274874564935964747700720346633553060599436248867060594109525253684123287203470569698132926698783271937347870377970166417790545376040192821861653720603357080728352430869385763451959769760270874,
  6098152775907236815632800611167241471331363948370747224817352085795816921500253005535092695775229230946426451957649151382827951631285792824444428090157351577252506722542677450570343943760204707038356641453469867284239375422019153412277704340905676038762191942239766410700947933678711019026571460931703415828534264488334607100873039811017089471983514719201785291387501604497847872365615733599532159801622235097658907824036542226105033211771186776171632923090444718131346229792208102644413847464223569927654799746895991643824655177591406839459154493952560921309203724235226680045015743070201799967479785058831039962031516371640384210917976717126282453143212039919411389164881172766217208001664880837876893285840512041903629,
  1371155374404262950302199703133455492281388741699468341706968565293086732657465823837408400875356750483757927681950142041250189214705345570804810186450626704561075130987073837991588762832700477319311068643774174920273324657249921416051033917944829431105879939982785230559889393175357454864173871432057324038299559848477737813523006914389400351463845556996652816824440976428527007705523511713914554897720791467067112485905345270172647492578214229670056537218156185289480653884092386218609502883263187706640427358404183276365198789360527953669935527731366163436706320124655586883197364392368078759052700861484797311996132896643074590858134517504954507637563804897550146941279518259958084022742802294154657798479548858593791,
  6582206696242334063485209270569240742847945905459491345130274022059212323624099931335815413698455734725023117712461598654900981640090464793107902945091722995480132154828474101409602824574503780999457117279054492047947521871041316449496540412897315085303794874833602966818217920652676982617131364599761377007610050963358514756048280137777367454659150939634527568405260638140182660151431362676536688548977344640682822614013698135978185334817995417419815020051469190461110934846436877632701514015795014947739826549617319594549368027599711678307092987102525049466299308457954745366501555912355839092280104312040847638807612849658698027902876352353867026063702913645347854338830090152668382450605024900025690177091530662161931,
  2275681084865218213753932127436087062770912369978248626893958837206732443348223111629794970035904193372023492452301569570966953249305640640531350962724288250913147269449017625536722419370978303289277186065315478284733125480071772287114481682800602610056725664256098386583651102553106288205463431740301164080649281856426238457023657097597523983244292827738439537869797574659414206714710381682478755705187608395044903373032340730905736894247611623528244972077069452455106279422443086184903857900758956777511734500932368223397351871557974628366152653147642761304725790367595397524484728792779027207467367009669389004189239920785172589221218749221502741169665793953577898030368598128806252862996991548525511334110731157215309,
  746420504620426168592332099985746579087109892211272768959247906218944900500936125596015574626633364080874154329425974501698359831685376440310049942730784600384088246587684505177608969211760473650479867470940754481637840092854273014080339542643702374272271357716733724126840232520450430552984684138154169880945452844594674415898573366254280044739419924420094508303471230564227680453378240910935028711110258470130360855628437062024647789766069997490424952427736515848512835186005346026171086264027286308485131219304768609496193970357026293565305401103651595711088736327432044478730540571748349619662140378255748974644039493799646867844898325724916693758022097582261170865219061415329130587213844433381508646563999041844754,
  3174145523170358394151669294467611271591587172985104655921998255318604875446952509604961291251318589949496252492786313729719455143636978143118430468581939145199484311975837175316674663945460571064820107628245622138721558831965839057075208802307889286949532135228611132502099441024737435705384937186257686865826890153875952342604374899095371528906200617473629795955214438147185468544331107082446060383679956410691216427451871987151051868150081355951783829766019249827051384189610854374238737988992089493300575789393383549695403853156406374645737583149969690255383671873850866908329595531504108234943047294165195259166232325318841572102056199621115913340866334004780169100393651578869711774538957467176467195549204638490729,
  2872636995237660830038722276907897725500761741102715431266658467142976109428906355604318422880395364487158475078330818574255040087115287389061340165851843743901718641576444786595232381827011679608352811581726429960410797749234896746325408633771683509129457643062543028679123641509808146532540846833387397432927920716099790992645292210930889407416024027770488586932490873500291408594057269385627363324257971548990541132444922762274746384645532260068868211522913901193164166171615164771499681524135493946202984688556227678862269879055796553595855628752410601540770663529188988220036609980314617925010756484739885731852118698173653380819892835095732647467946629513493424814856005337946397664983796812224274360117534394807039,
  2239295883438944106781189385410168388963228276914135037461242438135295926078106340920310293851081009570313328465558877102973673989337023907036084042269153750354632722921715805338267733757066295290675995306374345472226332406854461900209884591647178006585738873997197081441856734997674450142960084372431143950032625689437478642932287173530181106535566257625700017134988955496915822535677193526465858732217900023897327240807759238186889958997222270913557701867996517925623356036047232616584744507606318315831997336363424741382655817076313852128201653128203270923238423069525237190427756202337719725050455260444615605220137964169035055253943171266517009169666900532291005115168631776957242115903966485641813665747838550876683,
  4549276960793111882326532437578998008383557781133944096503527605496686230239730417862652736668690805570474871745453688937973095841079116707047758160738921879647728844465633994759822931767982376982863515669914128110844021802793803783820428429488534864934094229399774304838861530094317432987063239972567162414847352115807001067776643593594660730065367646753657985153636167261992859484888215891687902144271805509428815611666764909620401454324194762479623100936069349417060776806825001278286045953146523649435653823409969424152317126872876110439601711355362898539589203104259646601845523100663892877460827588468794005438171771423562700323854271793115908571139625040088955285987165144130246343141692685835142544010684517287444,
  4992067939223935776237873876806322117377718099369871347518828297422037316111602373267090004452952553758930976021550045676174243673804823938902615115591543989213209397087317811405908096854887802609177539545017054120052394408655807612613589644044387441503643139088541593929910112382333109820380278847126650427500858556705607713311038726840431408895028205425507096658684216597556137015997715641419382362236706294103359539303045004130756752734305841739583673492590127384146274629387612819598060050674308568291494478561456058593311802328160302596428993235819389482396462763629623686249651562958766620727670431785389753101527537477636964193732030129164904336456117351581549831532917563471054019374300685871183309050645508778496,
  5283857283562066482203628169477492536677053900710486364079715230058508072160962703001155392234445906539819430348051296978639232635083452953727817905279622545495917975283936839720243182307384076792253826307923433184270416683628310346789395123951827017650236562395040603560636653039386511602614691564388196141140846142269459673420024255715288397343563048453025404634030241523256446142728636186496765220864778031473584444045143575625413374460499548973049687093565983044899445388030952418291808138354702854715751857442334090909246094472672958333863772014015818093261310742413878128209450597186596717629956519584744823051108516381325516403084956858703208187463872403348465505904759913244638553979208394928433653473298996284948,
  2863589399499136264398527448688918484272672730796818761925633106958078156809049427218405399934391844505986085964232093102255161256620221115718389545295211767381104500459758039084884126062727850669317384886635312419933274033371346446037906401377534326761022056224699162242400948505070269739023558118519300355572125388444046648043652251003589435152446813890757943499829010282435310363332090822521733414939147838772633579027121013679753358226077487527150460065366081856885092695799259193840126795544989165317941814996392644247217964230139480960410474339682565465273570462381889090361024192941360022111046957178911946090598159143564802470078464389605125710137801700596999202102536459230134395904899415084981757717145895350786,
  683086362980449949283725968313894329837197397940052626215063642187969286048675682207984137951276153813511597482125252071335019158169847483734993300741791684810379972178518896440204594579683961647819273679714910747032077995646292630039399949685260022108906567799770659205065253351173659829103113722832997841979816671510582190992457577584280624702329809123997293047969479528581863293895968204977433222462934093534002701548773073266280025914114612681717368464894641683631774903527866671069131268874182120844033702246547354831384002622211240249454357710003616991378024563919278473747169498823393299075388183610576843970823856341224943356283473900477097511248261394185894314704367985615397903037619461354130147834436564183295,
  6810980009756571768810663484954888517441353748960275897571058587267957362488560210960132024850189516408492641987126641336081414661000708647533051543483331146289666628492006606050438494422653734544738912193604796771551941284834147608151377216442127625986347881750258932730768778880064533820326249827161852701164025418241029185806148998839782244832668361084532203033598858515371313921159937202641118185428825617454631244645102065510574245902467507548322247637827401675099623204389126682537473429320737367023042851314697335367376147003583361597745036458605904132464628037728398294517218388587234566857968553436033919356372333761801103104138454717504971222353121676818058872045651577690130960918457087740251938656673926955263,
  7270240452003445862134209146467493414359865546154402412218719017409577878040257535975616428359898397638213230194821279021458272742248162615159662376862506867321221050743068575389987684982474111535495277014637782382333388344650649999753845946737349444117279342480654855530305020402457620727429903658437724468174802851186637045159151173589525077502416774683492490707691217967865339841379017078128193402435310312406205535966088913842737659084870058903474558212210205741836849574982907953750764460143336157056367279022851260989321540110502062273050628693215436756668006627159029795559370139679149427848863621547725715331586368212926608754917035708005775123755304251148490853139033677244890153622197271935856076932883209903634,
  7704213723543488735143278687001384191704933637420354990711746268685738529371283123188252992249515846711352290417056229391962524376611322201897257934391199098626717313851767334286506814932890921204484232614473235285753090965321134863868366756477858499254441354273525841615083901166325323668238657926163704023604983024383507903256839625722468814827050033329714490676850111853711984780874423414660235742595883527493126166894320144669723999475088582468859087017350874925555489060012872384780277893507642409490900836570091026664688621579468692033065783086554412971468780546155662837289712558804762492729666964025280169127141565022902795998480008233665347026894388069069276046171574871323971482328364663136434666731692492210699,
  2135247224748229246872120513801556786202691919966868539109219876697231818881256708847859783238544951551325430354177770019242801693086985772467935329831676747385730268288537198851785114379734866998746245665858226760001991295428161786343508966028144629866576040974739828424375142040929905618604652404838448653584755412526365337445291406146762959676409294833869592071629580837091681895500804248553153588406509954495463522209370898561988439300313762452509578665025880212834880391425494831962299909062936677227562639823209502609008276428645328714271796577879067659796601790618854421109169175748014876972180802537656531566425983709596792261148204403336520946308521643984862586174687266145660652064866113333704214926774334039562,
  2135247251693587175922107127325891228637813720024589169133423486201368884531622683986331256338488566369428785848441286947577378666474034436270772481593774914170495504583753508817631773630815302308753768064662074109122461786272699092309290820244578837105781176657034691957921616615446475188423144800536560436879974129662314415290169052592672307949553577939678383347581019303153205341566560353669589776615939425478792251311092802194994410289701486023457007919690150449559523692206981203486886872637865691720932117468088716454448632940284049934006016514001874641363110476110072939199454924964197989573316946228877097968915037625709518335634275400194889990324417443155338540912621938956768510171160171346894203526239444143615,
  9079592045011809935768043679361700597275633117473054183050648999516850383361733595171347140636184730954306396665758660226393860831417375294224340388041463608446371949147715273876604649700299726975576579956862954992905766028579251741817636601340847713625550437464730283198603994388203622750733723256194419759840379569685819055093218227065856612234675575794518598553796621539211037279430022521084910478375045866662134750021657569749612601671523942809844637672122624947398316123162035566302256771393546815159879498015487958052394555882101733592844899518767797511554842594496024139221268748180150588710032586478398934975526667277948431680722890643000461779937205200114310507258375467488223735125175620839234164725587682749954,
  1832148332067887395114047109768699941168224587185964575455847602783966105670184543086591165468193034853193618826534889618488684819858930228132290554481663897694596288053565137459513025129735609022041571526862699347394463410359213464309401497340262882587344061304037853250151697036694085901593802160801010990459547606836656793649810874580505978327642080064926805415290365854322163428258153193115366112713364460651748789359275783820503746153979737061089232427461523617595231130814868303933013896617273097216209956458182747365108486691402942335821676242402380199743019822651017839147950432919753751086156958099649310266318260972618279018038193050369894218004951673195740120703999494792371994998745323275454619847890529932306,
  3849792272559930451758544513694944222446345798120922526622716758235117492465128091904223811665502098573486845180993114192261643614037985118521230590164213179823515387349641203549909888314621471603168946071471021061595107108672008009878096685551752916199860649006027656369080689985135748638690652668277434240658189216772982689820279060278830916154039052725092936301223943872662057441631319566330899575421361352630865769844084346875866277780159166353330639643417162245933275289681824467344735128555965370986252797748997743450887966284468483150926604006604885847119094152727207218573219049784404935648320092675991233140773767994160940228071818893428009915737269072955857849010260524471192610310163594008511988843205987153411,
  271414865469963372457328088281226072209940160925982811389381672339478590740357734477540808446610991190248762238306529304931427249575623599713605852668122828548975920843573120311322777867066404764544986355918588524595355802023401188570689025166863946211027062794785150600523336444493262130745480485590564184304237687829633735297921300793540124634566904507363445700682217409255187607896790164224800065393237375411602277083984021486614981446463840189272609527974412605493544216534782349397921721876300552625356947522737918191173042523457401349274646445038246962834991734272158757799664652259363042583241918978391567728403385066127410159874311132446590923226881900626304642263978834841626488875705996772674188484300000238096,
  10862189947305700290140746549761679952933745319379180020595539877848530420141441718647731230165303217457767632788870169448016979982292671023892331226683203876027024561271433967726229680671447106078985174370812276051545348083727705881008051996135937041527149472092520908599088861224944482844526078683253932079466422558555974719563171552125073000488389812550676581022525503999569447621200869491666821880290299362057762291149061432691400966713286553101627768289671605699454067634926780713267389693796192948286951112252144285254445399291696645634865091841366953390384468267864350682431341423411788681842230110724812785994735019004510217920699696087813858467638003800089251896207523942779547943076151700517993496101665623783935,
  5175284879599381607412374912182168083919693013107844473970858850742580895513394324599687939438549769111393145364875236789916100457023266134292922089477170615251420888426485437687458638781809407629322584235445972790578231747128701352495542732845789775712576883168257064500771472534843387025481039810674131115828979264119034239531501603044055732496596317789661608453793759962855553030251284436999269920388614399061554060362874381869793935885762802042180621349833864482710142610788349858422002147352615901240652600494466143015656059688624071950857781853749668728170368529973305978362227944139522014437202035752005167446222022810334515958914781049179759496806787564527684189018321119108528578247207447473497493834004919572735,
  11784686985280042971300616568958824921080229707473786772108176500995069079310195142361438286713100396993617819056669147712683316646962112400994189411893610214232163746529439909642574785362007592905936837263197587994841471475601611654756304351872309728986017113649998130819361496092773183728712424846886596844270715031126906910344603217689319051426325366488196559508481998884906325639769817526695782335204303614319258491298439443922146338897972795691570599607943100488826978177404887013157710500667103451417706040996407900598006886670683851686082439725888906845157291425406144023900775078767665003507859463029091205388454540347691926991200710945037046939623385636971632113206024679273582240904350507640935250527716825460735,
  2840970450621491988908033972515323311196703705142551919994935994141129601212908109578285439358750297049925896896636951862545943213741428584796093430475021921180943293143515851593932771943464246757976904563431948068412328072166294890797258609503816886931549114753001973370433693101963201322691047832758245658776279588423419591992913387393470363867022199525839393929307562054747699222370970547938468281336072529014613736382696389321718197783076382767348126397708827024651911795469144195276027389742172497370818190285926697578091658605379060600271815083394885214454710463129382863804253215575117532725877698038092764251319873478234873983248324134409782746871480357779580316421286101133118327224038444144025386055548103436820,
  3279785409564436266165361989990786347653181284380243962850634518841434307479840671741721406738859794088735254898487973925274918775959571927983691675681495037140476630437296935808863071514646356270866882052899997883811393134877639874222626806469668466277779155615115898501400449059617418680114530412202037212013536017900003166173496971110923152494940398572032461334375886025657853992888150259688333183384697595034206356526624590515920535962720087402020906818451414725575383370416532031305849306758872724524305510160643636761755947794686604044727427083748980569168129052470933476479423512829552690555662627978363443791153104533548197276469118504540442062329261019614793077550300224389793252172575826404642477303243110780427,
  3329547954450934383986899191617393556277077331803360534107915608884258202852957082957189140540949079109344805937346581121259289797573515976010968625750699833955512751380244035822524990628415893613515622780405049533482791199933843872099701911468286683000652682357703171088080593874303831078972177489876763183960554345342493544816454611190068405454298583750365619522587254013210349462548318888278516494423454247638861159777850046605689346187210870537771703063879204678871742807332792174805912671703477497553834114261272068792607032723579623924995254911386832615398956798715217377863962525681489181072805403638695182295324393220437015297632301419509904482824002486337535722226723552374856445252474833983494784690699792233983,
  221652536164438146961174278274483322853415895023696562858347742678410729741059234787623031634845919170172902505187146365914213556199059275074454437300678848035103812263028699210036934802541692204873935907499415943683710437886150434363299384050437960278631771815760704736764724879421908919104411026381519036103129869100441433657001910282200570979567646166303783056831095051423407401558909046632475662479699409994563674964859480563532948144183180252406319821236377029515389943383702952477405106786456667767373516488479396988506570918613486760742912903548268610950866485934257070525225991789124425182956182508451172409860443228836005550099263855060886601625389110803226996736381665794410163856344152574496533248979677959682,
  379987847936720791614779233511287664736823394552623895016886083872199688689613820167098865927308667895088553747954271933631703508715808530111911127054595868022738095873415953088492849201191146519985736927970869290927997118324035104356620473478188666099329264075495155954323752047313955500303246128254575417512008012080838124824564253116054399359092567649014666157904835171527351786763331192933291889067850213358004153586502216044800323475364835368512712043896756321248042746992096928313417521859025717853956955359835500350525017468766387002587657172833718548011892898816895536268913303312783423730524131304969352370375943073238792958258851623031683098222092641671466634646410487031475673145223824967135595965553133503487,
  3754791371387431147670895742789748065847570143453868774036663604364707957916804574357708144168626483900191628984466731972142794802966613856427726942617060962196473432492066212910101473446165872951004759923883695877779132527759048385694552453390100203137510414442351875038789604010203407438122913466110618626233419879461560061962280265795814302324252680544002645290358434265021756874648782464739658682678860965501347877409636145413009162758593924129985108244538867540775992559724895436453067163536727350292522397753950404813831768548161654932620373775516550171644647146204253422292421754920067371370710866740814856178820004895384645306279916966421938438021993889979367774358794218238798229194531928125089414172816432983295,
  5519098856368362803971683341780839910115679763640972644301283178437322645377049234517365717196519003817737064038632909738573355690140473831154489081949376484696152653192369967746918966309190946997856797331107218877612796965127389927682708095476462629466415440640624473961259772612751796683502522998725879106751865855609971847910434971596478945996888433008193053692552512926370156654784440922243836507295443800374547626096581242065345848914263842687639822121378724953319278195859809316222970371565421810928250179249046284270301333259651298049536360959130834916340080200790930961491636086290354529369707800861487029770609832416477935498315701470155100395982309130179213646300938735376190549085896559536421442830115388249343,
  5645767111071409991624304341575570677750180119295036391662583038877826278817403951740030520532134688648570786779785377909098128294318082988123341653076754251373194429692299004957983825871396093761712391943961327465881664015877523921296066157813444064181861097502316432829265589377636078369389535479469097787088577767666385674395780571796885767452078462936182529946527672280922492635467003422666929371284978424823491388612919293463215384802778498665741238384453734052394455722468137527299268030719007407359126096690166699675719374011324165753466867457648913684875239356270484834214804801742175939454928466615303949220950363068659028867085233880626282659020211094386413398069945805326833146660687292380717544902279559964179,
  2700730061043110605831000425264271358754434778863021117463034325276481411668979877533152505572407792389466926818393527296010815821227998147294510309873877829621268534150430790040960541379863451207108533248394796206723529604514886923915807751349701494952528231574151259120201301792547632879938240267996817307042243344468639557377718807267061070778896182562837161394094263540756465864422760314866475951845092736067812996066284856074313181197008762758024195244821450719288736355940592074347942819788147096328320441416205872609520990578331403930122956899567705339986121115514040298800757294682774115791883175581959530983832069064304850288137639576879961554845111244350172635632716542635083010263876559722396641674874336397828,
  3343119739032153648736533335338316091460076452331074079408735186422667048256221874554206245635986427821033952616243314672310395302180122890276079289272659582768402590202461273587942656095727300349674324988699736808773864636026095204417724600649942889953847486232221113189191293218744833511931758465469629051076215714728740772175655820724434321714366804550831389671969464777346502422730804274966637395407175782871157436382497038972659754171828352198762409523545148153758462382292310009164892323767938266370333389332224145486226061958711097741659644374739467647515356529949502832847100351061876945948783886053515189127153809381422916329701285187888957508401229464956746501850022569809920337591837043920322076690524094193834,
  411655066543466209546713713414482109927236752331995460056210120553207085982432169224652190948570586635279370943490996018782548935360695485126736946696175505405976290111340600341268646060686646911656919238966923971505955176927053408668247443025309392893961276078492898190093763404931651528110545830968944229516288872785144971270835909766901894255208437067776588804402198999586306774227092341235345457375436886630258736303851574833901357034151335594924621361233796371319851228812301126462553350674350084518101015973100448676314575602503664808041423772678183025736774908697001083909675251974679404052797896378473321674006727957090053386100807196237673024673230938855368321046691182370908237753530573799564602004282343116031,
  1931673826572371882760898772619487927638174052370051469477995933434058874514338580462583929525867712907068270941795612544233644386837067773478399675934949094041128651806293930994398661233169424554947368235557234017887411585543408549849038744801526258582244305407669284973437222669286242895281817735767589209061455887170106366717537256736420380142071811255026252718889717586602643644414401118744172557932702088822201156959628953793329052575889913577009066211817508771909756736800271049019280054550075472573622339676253448337725627101126071569339403768816153859657668354179098195379564868146527694627555154286908269025023636589128220383889596413841743136112804333497650635387112789157364408859177317078703080385462504683129,
  4736470325236339415450606340595249711042259102433083904806284604766519761357649909707535693526292285217780576728926576201918809048563824863079072365502526467349649443940691871922429866233691488086800971866939832312334630040848379476014207024385230378533237048483052347267919196069814485186505624224324732809706498259473947133175279992647194694888068161639611156169485374175976210619923660688414910229495866776310127236267726833155721961032747615802883393512453234521351636456525298953949411396635196480036887203759514051156730066517039882647329193019492791348800013104146084868123269024541567528097533425632574555467248760137147656967527931512297835021147614965912459021093619623334876063695936695999701973689898874547199,
  3338595981612566591136642597289649286278632616489556042547736002672473424003291546780828458842834185286616582833299091525458355169565814178991746454462223561752808670357547908180063359994439864025682257611143701738924729810596672067018260713896036782469816017817898761563328693591952771440100292697681770939804606966839050145941835139107094024403256143881485498362109165534161952782916904930182819419211170597032534974932589502153274482517699598840163608966116229506433248989492833702275583165570731635242483576251971530156803644441727272648724016012889422523081505636467052134618107058386990394951750996542831257214340954875173812946671693862548003686126578105055200203100945343842183768060287183507302285112103162404863,
  4198129532426885796994195449353852258982008249103953884994946477062493676793761484582257926285278311528650615851332062392169242510751379220364560442506515920567425694905644316311429755929137779356275188770475135707842857929202061466745472883285077848963106481797565007442232862290704122636024283995885810109025311214769613712028612369781332024704620677977132171112102672423935274875679127151570119125557061857375938463169988515222401950363279478568135073064283074025484552292084361284049654548428712426807004918014830334251248650304200221701555467793680039756192699238247851421483486055730080025474171821649574737200191480435303418791366640187209130575594850444572398485179462709405059293157118913704454615964502314689026,
  3460740398036712919723433552449584240052717941102214050680660947398938314318198257284561338386191750291187057570622943628651610088322677518249846814355326044658629586858078654228910831310666458878239915568832690012340182095699520290989290755711994761128679827390945264383187079883058565365199843303059010698205174881252552478502329134448906546499688866975107626057248135726714237621006015150196483772312313709465834154656503505227895488561131025616396298839832338029482722817642939913396755739420148563953886460321019543808186706735953356796678743568382020200294419243827485488110034844529432652073633580909588268509593588523756389560774347916325420077581886844061629880319092685834744891587955739449998954207872254216193,
  1239521435026567289887564067311289996835337263146497871158936540156828505361281618017354279927081931544336125607955139195965191661467377002752863089834810325190084974471330617530047097431462714153994077222693148557656102893591535115133857934568744255727155141265536880913275603890064206563901847578370646487840807781984680767367086729783095513428208823961748653865562116996973009454288231003177727099018956513702507932148196752900543788219639864545952302745287902632084860538089279895761613695810358683480193775905675121634627981089377534999013424260371584494028265148533485416915384238768880040771660154871906491732898097281361812835288671421126010320338676832616220386965779936454070090726962197398391414639187947710996,
  3863364461606274890882068900793341054089631833778182847997863732482569242270004028142345478721108897987063508206546799151129970716274319775948637560692734508733324415049427523515226852075454396448420015061150518196253414040366156767821757432862382510434794261160228812077482048979263135036298706972211003738518569472420392572309011966697988376091127507470950462722309260739774860975570757475288668940268878837814563877091575351998439451455947198893427385177920778894904118825534482473163914376102123676133629653844632072611830108579850249293072514409890206215578017437579193248748320598731248932836106122128388900358421390750604191251635473907273975600769108398897730594287980169196560903706385476969653990492690357211139,
  5944342515976572830339500174004006560545991854732342341272804099436486537324393086055784773738516170149281183348055532241152329089863180941558745802550453535661883647050005785324232905281960859113438011893432142121853534770908095856891350397661191929923617467107013792135948320639180271567545056432135049225987690370517912857214209623966857858794179589257985023530716744235934135807877471244412144594560064245336368499071186555552704189383713119790767935155398925284031780191561230765460134421158432396236303151414888725394828163766048215683832682437430616179606873098323057609656535497555776781410749514500192235340859055858139230438549223300097309063062718997440560001447755036027078363036181922010411265741127137964556,
  20814498929340796671417005559557235087552391389270749682281089509663663479355445057965011863896265990982120373781208378372253439804228305835189417664812023999405335266511012545060977914946981265767978609908478342295010931563695498357422370665733869907577458463018695898457514920805702904704967850431532146084822619004923910722214333867787064306209791596524842711768823031576915503284616948866306672911761954768705272391353612231964474464118337251799424658987679482685561814266806691149053332034538009838977581152015280501091534578160904754653580145963663806399017889641301297967504935340530329062393277503259242813936160696119613442138919433924840971979589882691474780720130746499761787864181674687075653774699699932306943,
  21267115179715487516823197171189880732019403045015443653203560252199915086879426955989062988987117833240152542529883435993514202692037440403345665387584127451182246365963538293630587609615932123832972989676577220276120022766723874752423378518563975328417219998977389648895341876008134519650731058109800224894560839905938171874015310218916691916861989067658468791677223057045431821412923496699408612954668534429862397646022126797370302305900714711667576397420833479687942455856668580345248286507358394351356875468337718943027191466638591252505490928231804547058433282918496220373952891359250488096469467330155195710209724306594701852769563770525754615906437662092229697392977006328549659573419608565834766956287288202667775,
  6564112139809179482041040270574505522752792667741686248622284980483197257218688802739543500652626401382784631153882164051010970125131376665612174849210975702318274493656351358351757551286771024071757967402582151551003223145660262506727793398937647448348546888580001936642403089279951806564854318040225951232231746685197341237374845019091497162898249644465589820909475451031453477469825513336253179950290490946476579385740627539777373037194854850129635560931047169871445932083415118858917872195143604538494072065971748434026338386612737482062958384234680071939533794248045395820403015650381086033751681208692184523468298103000749896435690004895984069578711437277295259935209778789181243000467003961721793113651855323715071,
  6310775711266609048952784900716453576760245150335460163994672491118838701355720398426760739572076667382690588517776200860042370498870588304179179879410980602249933357061361447376066745999689906386705632755920270233281028882284115496825062491204870427940476556936855355934654771836291784810077135564381268494788714500888172953704690298075673641633514379227162683790380164211396491780675635935275700518396257610541791803221886827669833706621640301871032233715384071177028222136366567092403629834446571918391925720362979867149216125046363593483956120264184309498607302834855558746661566442390459603267723184754367289575139092414230527244578803120400753760465992817348501153921766758677896767018539917880768368087007493276180,
  22651329303806177847211878182170443297862917565307777747075747243731121587602604893776750634272643810446848653712291230417591310341642783996691617025944557886757021901772336412579388821376420969576780198564038144619378174590555482706066264009790734597087556932236496228487847282554241216147960318282718597667324477063543624091091686355004567478098933306174779986841675163228600222082976611050286640881448812568814505754525913594083501771951029126765000075592761618242232583885313360431344415782277353719908225029850519659960948477811693027959904778658865539736155536414451954920684444822261093714132284708655570480906587069973279938008797574048012780554571785887124696780549556257022248814094401628998461380072148178401535,
  637848707901038773734243138805067158652313502581306335449192914447609873656705840587745317024103101313894571046049710581472179740585488965145959737955049069475442476989629489814652613029456480847298437077749837443081605073474267440411368697329622290414633865947683749728888081646787625429346968332750561617938513801206311360544274080032325116484715208535286889941041442899600997793551850034383254695726348032240705483903713841490794905999003978496781277334765397784844735944230640499370846292491055373316368385378290270971880129812194528053999877314176391842146655938275375399190943377331248900170354437270156697965518446923274930063423165799780810122538037436487930121151880862495519464438865797496888466897448178256386,
  23546772030242458177679227607484127203929592602112115848463574176400361074449624711588001744620499257743701351855943826875176284161909550441786079710552635182336580222244380407673032779529053838552963958072505169305424751882974505665798846222319192522269913828783241684518466691926216037570170299961425357283403480677046086679723958645926445285584671629159227950743227099156055475346027891402405203902426523456086864813991922998426458309818074262937304931899935027059345892960035545935454209925950570657818705237111396536920057570041190279091940776668629304003382033370618847356231082678886940063271264004952761152116614775370515654787340142809999158603686516561386901414355902645870123397374786848969921079386861183692307,
  6613874792680444562648833738035611579825683173978177312925507012941764124299978897008627069655712021294497870805658836519576528269745327551403140790768015183593017386142715374946225311632142494625049635677049336450841927893773945565349201831102680457283565671449243775843231462891956398553737191486420527419376343755493130655035914169974992963503410129794017436071758815773628697048223623035302151651974906596690723777206953905377370376340908504019985906319485332967329339462605528255134045273652103174388137950761354120541428103623572152601823752901822036091461580031188715749374212914741253956371817434192026790843398420976204269198073022977592141311845675017727864569443853777123776965338711676375578080080820427837964,
  24469765467129135528406053610915059495911828453524344328053010988358817816213498740572348135599459705651960932643619811314725943684627580181114973623455209614354301756134928468110578554789146510528534102234012455494440463625989480683446074418447461866021606314358353046480576553328599188602077836874662536197794631610915040489537099200766658837326781865759666516193391079198537915960021281140700938894837510999411645042671969721195202081263662117084236974672631462084124559705650278839611579799143719261517343556133908932833601924446840028872486855806171651093694680715914851227539924214143945412097247287628111951913757791260006948011529850292260694522342434406688138375938617015727233522113888568105900143533134356783615,
  4288608094247981123716191900339422066899618740476275925613032712274608235561154437011580346390240206349046406166380734528325327770382850589787755394693096654286245409059902420358316520428893686272521065898138071169014811421281905023624938858824401018743767576089015742146711132909772403514770542030436685605567599917601837856481269442434125637979989319423176713757734018179167132222652154408012969916680206420123166679733020123462650803589707523282392586104433097470002352501462665199509205432011864913164133507686539754929202588080781828368978169732795300079796425934745499279788751442512252984136947296873481679240016034171449592192278172026281666715721914542680195281990764581298487405423805881153780145976848424442390,
  25347358834891423735332566143348412412212497872991784923927580530380350622533265034804465516762098464068163510541111304619013730641264981744266479192402048718708668695010138807747126068277014007864417696029930183418717690318335208907147912550496738556053442028491450816968778478480591033944361170989414702493949648061125789960721445688715576025657452617915756977012127851236969055826370141537896469256060842757113839469251517871031581591042269337456019688235346671082206657388174463400283184695979740192288236826868350809902456815796361961294336401426961924368675118211873233929084505005756627206745171687932694404588584991163107847857396979086767603197254969247632201935481012362848488970217433526041147291620354160950801,
  88376882846207036593980156168895391951021231344980101294547761504375346051090076007387558642007501296788805049095505854660462802877111488560331068338940162922220051616173625080552898425706963815430722406896563790415594946667406145926423213916184035394952909566624842810840388079681874703618109083488909180133398080961507090299910972668070027557581154229754948910469276705868440743484733845337255274640480971697528088089304243770974492067131390626279439682780551985335984823448564837763254601392259289295371445407474336729312518354934712932887238247047697]

end Summit.Cover

/-!
A decision tree covers all pairwise-intersecting families of rows.
At a split on i, a family either omits i or lies in its neighborhood.
At a leaf the entire surviving candidate mask lies in the foot of one
of the four-slot frames. The checker does not assume maximality, nonempty
families, or any special structure of the inclusion graph.
-/

namespace Summit.Cover
open Finset

private def neighborhood (i : ℕ) : ℕ := neighbors.getD i 0

private def rowCheck (c : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, b => ((b % 2 == 1) || ((c &&& x) == 0)) && rowCheck c xs (b / 2)

private theorem rowCheck_sound {c b j : ℕ} {xs : List ℕ}
    (h : rowCheck c xs b = true) (hne : (c &&& xs.getD j 0) ≠ 0) :
    b.testBit j = true := by
  induction xs generalizing b j with
  | nil => simp at hne
  | cons x xs ih =>
    rw [rowCheck, Bool.and_eq_true] at h
    cases j with
    | zero =>
      rw [List.getD_cons_zero] at hne
      rw [Nat.testBit_zero, decide_eq_true_eq]
      simpa only [Bool.or_eq_true, beq_iff_eq, hne, or_false] using h.1
    | succ j =>
      rw [List.getD_cons_succ] at hne
      rw [Nat.testBit_succ]
      exact ih h.2 hne

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem neighborhoods_checked :
    (List.range 176).all (fun i => rowCheck (code i) codes (neighborhood i)) = true := by
  decide +kernel

private theorem meet_bit {i j : ℕ} (hi : i ∈ I) (h : (row i ∩ row j).Nonempty) :
    (neighborhood i).testBit j = true := by
  have hcheck := List.all_eq_true.mp neighborhoods_checked i
    (List.mem_range.mpr (mem_range.mp hi))
  apply rowCheck_sound hcheck
  obtain ⟨x,hx⟩ := h
  obtain ⟨hxi,hxj⟩ := mem_inter.mp hx
  have ht : (code i &&& code j).testBit x = true := by
    rw [Nat.testBit_and, (mem_row.mp hxi).2, (mem_row.mp hxj).2]
    rfl
  intro hz
  change (code i &&& code j) = 0 at hz
  simp only [hz, Nat.zero_testBit, Bool.false_eq_true] at ht

private def slotMask (s : Slot) : ℕ := 2^s.1 ||| 2^s.2

private def footMask (f : Frame) : ℕ :=
  slotMask f.a ||| slotMask f.b ||| slotMask f.c ||| slotMask f.d

private def slotOK (s : Slot) : Bool :=
  decide (s.1 < 176) && decide (s.2 < 176) &&
  ((s.1 == s.2) || ((code s.1 &&& code s.2) == code s.1))

private def valid (f : Frame) : Bool :=
  let a := slotMask f.a
  let b := slotMask f.b
  let c := slotMask f.c
  let d := slotMask f.d
  slotOK f.a && slotOK f.b && slotOK f.c && slotOK f.d &&
    ((a &&& b) == 0) && (((a ||| b) &&& c) == 0) && (((a ||| b ||| c) &&& d) == 0)

private theorem slotOK_sound {s : Slot} (h : slotOK s = true) : admissible s := by
  simp only [slotOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨mem_range.mpr h.1.1, mem_range.mpr h.1.2, ?_⟩
  rcases h.2 with eq | hsub
  · rw [eq]
  intro x hx
  obtain ⟨hx, ht⟩ := mem_row.mp hx
  apply mem_row.mpr
  refine ⟨hx, ?_⟩
  have hb := congrArg (fun k : ℕ => k.testBit x) hsub
  simpa only [Nat.testBit_and, ht, Bool.true_and] using hb

private def represents (n : ℕ) (A : Finset ℕ) := ∀ i : ℕ, n.testBit i = true ↔ i ∈ A

private theorem slot_spec (s : Slot) : represents (slotMask s) (sides s) := by
  intro i
  simp only [slotMask, sides, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
    decide_eq_true_eq, mem_insert, mem_singleton]
  exact or_congr eq_comm eq_comm

private theorem union_spec {n m : ℕ} {A B : Finset ℕ}
    (ha : represents n A) (hb : represents m B) : represents (n ||| m) (A ∪ B) := by
  intro i
  rw [Nat.testBit_or, Bool.or_eq_true, ha i, hb i, mem_union]

private theorem disjoint_spec {n m : ℕ} {A B : Finset ℕ}
    (ha : represents n A) (hb : represents m B) (h : (n &&& m) = 0) : Disjoint A B := by
  apply disjoint_left.mpr
  intro i hi hj
  have ht : (n &&& m).testBit i = true := by
    rw [Nat.testBit_and, (ha i).mpr hi, (hb i).mpr hj]
    rfl
  simp only [h, Nat.zero_testBit, Bool.false_eq_true] at ht

private theorem foot_spec (f : Frame) : represents (footMask f) f.foot :=
  union_spec (union_spec (union_spec (slot_spec f.a) (slot_spec f.b))
    (slot_spec f.c)) (slot_spec f.d)

private theorem valid_sound {f : Frame} (h : valid f = true) : f.Valid := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hab⟩,habc⟩,habcd⟩ := h
  have h1 := slot_spec f.a
  have h2 := slot_spec f.b
  have h3 := slot_spec f.c
  have h4 := slot_spec f.d
  exact ⟨slotOK_sound ha, slotOK_sound hb, slotOK_sound hc, slotOK_sound hd,
    disjoint_spec h1 h2 hab,
    disjoint_spec (union_spec h1 h2) h3 habc,
    disjoint_spec (union_spec (union_spec h1 h2) h3) h4 habcd⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem frames_checked : check valid 0 1659 = true := by
  decide +kernel

theorem frame_valid {k : ℕ} (hk : k < 1659) : (frame k).Valid :=
  valid_sound (check_sound frames_checked (Nat.zero_le k) hk)

private def universeMask : ℕ := 2^176 - 1

private def instruction (p : ℕ) : ℕ :=
  (instructions.getD (p / 100) 0 >>> (24 * (p % 100))) % 16777216

private def walk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, p, S =>
    let i := instruction p % 256
    let k := instruction p / 256
    if i < 176 then
      walk n (p+1) (S &&& neighborhood i) && walk n k (S &&& (universeMask ^^^ 2^i))
    else
      decide (k < 1659) && ((S &&& footMask (frame k)) == S)

private theorem universe_bit {j : ℕ} (hj : j ∈ I) : universeMask.testBit j = true := by
  rw [universeMask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact mem_range.mp hj

private theorem walk_sound (F : Finset ℕ) (sub : F ⊆ I)
    (meet : ∀ i ∈ F, ∀ j ∈ F, (row i ∩ row j).Nonempty)
    {n p S : ℕ} (ok : walk n p S = true) (inside : ∀ j ∈ F, S.testBit j = true) :
    ∃ k < 1659, F ⊆ (frame k).foot := by
  induction n generalizing p S with
  | zero => simp [walk] at ok
  | succ n ih =>
    simp only [walk] at ok
    split at ok
    · rw [Bool.and_eq_true] at ok
      by_cases hi : instruction p % 256 ∈ F
      · apply ih ok.1
        intro j hj
        rw [Nat.testBit_and, inside j hj, meet_bit (sub hi) (meet _ hi j hj)]
        rfl
      · apply ih ok.2
        intro j hj
        have hn : instruction p % 256 ≠ j := fun he => hi (he.symm ▸ hj)
        simp only [Nat.testBit_and, Nat.testBit_xor, inside j hj, universe_bit (sub hj),
          Nat.testBit_two_pow, decide_eq_false hn]
        rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
      refine ⟨instruction p / 256, ok.1, ?_⟩
      intro j hj
      apply (foot_spec _ j).mp
      have hb := congrArg (fun a : ℕ => a.testBit j) ok.2
      simpa only [Nat.testBit_and, inside j hj, Bool.true_and] using hb

set_option maxRecDepth 16384 in
set_option maxHeartbeats 15000000 in
private theorem tree_checked : walk 172 0 universeMask = true := by
  decide +kernel

theorem cover_index (F : Finset ℕ) (sub : F ⊆ I)
    (meet : ∀ i ∈ F, ∀ j ∈ F, (row i ∩ row j).Nonempty) :
    ∃ k < 1659, F ⊆ (frame k).foot :=
  walk_sound F sub meet tree_checked (fun _ hj => universe_bit (sub hj))

theorem coverage (eval : Frame → Bool) (checked : ∀ k < 1659, eval (frame k) = true) :
    ∀ F ⊆ I, (∀ i ∈ F, ∀ j ∈ F, (row i ∩ row j).Nonempty) →
      ∃ f : Frame, F ⊆ f.foot ∧ f.Valid ∧ eval f = true := by
  intro F sub meet
  obtain ⟨k,hk,hF⟩ := cover_index F sub meet
  exact ⟨frame k,hF,frame_valid hk,checked k hk⟩

end Summit.Cover

-- Normals0
namespace Summit.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked0 : Cover.check eval 0 210 = true := by decide +kernel

end Summit.Gale

-- Normals1
namespace Summit.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked210 : Cover.check eval 210 210 = true := by decide +kernel

end Summit.Gale

-- Normals2
namespace Summit.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked420 : Cover.check eval 420 210 = true := by decide +kernel

end Summit.Gale

-- Normals3
namespace Summit.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked630 : Cover.check eval 630 210 = true := by decide +kernel

end Summit.Gale

-- Normals4
namespace Summit.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked840 : Cover.check eval 840 210 = true := by decide +kernel

end Summit.Gale

-- Normals5
namespace Summit.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked1050 : Cover.check eval 1050 210 = true := by decide +kernel

end Summit.Gale

-- Normals6
namespace Summit.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked1260 : Cover.check eval 1260 210 = true := by decide +kernel

end Summit.Gale

-- Normals7
namespace Summit.Gale

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem checked1470 : Cover.check eval 1470 189 = true := by decide +kernel

end Summit.Gale

-- Intersect
namespace Summit
open Finset

namespace Gale
theorem tested (k : ℕ) (hk : k < 1659) : eval (Cover.frame k) = true := by
  by_cases h210 : k < 210
  · exact Cover.check_sound checked0 (by omega) h210
  by_cases h420 : k < 420
  · exact Cover.check_sound checked210 (by omega) h420
  by_cases h630 : k < 630
  · exact Cover.check_sound checked420 (by omega) h630
  by_cases h840 : k < 840
  · exact Cover.check_sound checked630 (by omega) h840
  by_cases h1050 : k < 1050
  · exact Cover.check_sound checked840 (by omega) h1050
  by_cases h1260 : k < 1260
  · exact Cover.check_sound checked1050 (by omega) h1260
  by_cases h1470 : k < 1470
  · exact Cover.check_sound checked1260 (by omega) h1470
  exact Cover.check_sound checked1470 (by omega) hk
end Gale

/-- Any family of mutually meeting active rows fits into four slots.
Nested readings combine within a slot. The five integral dual relations
annihilate these four coefficients and the possible erased reading. -/
theorem intersecting {m d : ℕ → ℝ} {e : ℕ} (he : e ∈ I) (h : Scene e m d)
    (meet : ∀ i ∈ active e d, ∀ j ∈ active e d, (row i ∩ row j).Nonempty) :
    ∀ x ∈ D, d x = 0 := by
  obtain ⟨f,sub,valid,ok⟩ := Cover.coverage Gale.eval Gale.tested (active e d)
    (fun _ hi => active_label hi) meet
  exact full_rank (Gale.projected he h sub valid ok)

end Summit
