import Mathlib
import Conjectures.TriangleLogSaving.Oj05.Incidence
import Conjectures.TriangleLogSaving.Oj05.LeftInverse
import Conjectures.TriangleLogSaving.Oj05.Frames

/- Adapted from the Apache-2.0 Oh05 proofs by carl-joseph-lee,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c33fb4e14d98/lean/Conjectures/TriangleLogSaving/Oh05
Modified for Oj05: changed completion, incidence tables, linear algebra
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
private theorem points : ∀ i ∈ I, small (g i) (2^8) = true := by decide +kernel

private theorem fits (n : V) (s : small n (2^40) = true) {i : ℕ} (hi : i ∈ I) :
    |dot n (g i)| < (2:ℤ)^63 := by
  rw [dot_sum]
  refine (abs_sum_le_sum_abs _ _).trans_lt ?_
  have ub (k : Fin 5) : |n.get k * (g i).get k| ≤ ((2^40:ℕ):ℤ) * ((2^8:ℕ):ℤ) := by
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
  34792119313768987312088492815026275015928298338254338,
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
  2923003798059286070673755580785199833137837408837,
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
  1461501637341536742169964216367911270573935198211,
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
  24040435274415281441137806676853055813453005790682626,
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
  1464402218188753057687861520571021078059247246958,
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
  466081851589971790540949390016588387851793663224249637380594003223013881170745448626404581452303228984811016533736295376403505558895065149859910796459563470172203494065735176512848446663344589339049879289780491517064704725167199032912955593461795919034013808357066705474142112832228616661551000571414795858307895919933731380132032314885505050226774820166320679597402991005653127727706974823340366436972354717444152644419214898239776362845847116207001987645992140424060937188077564242658492293255173279840559388102488397795672933095799627769205772737736094833927802447225515529279756775607985453911269745083320579990438503546355144261368495981483975157865422469975720888539036332210697087692522448152459973865167982168602,
  6093628910630290127795263781118018308540880197463190563977262939150575810077327241197948223997865862010383332768471377888987791772164421325866964405420435199120912850503658335258214156245051418922702532607370253231742238858553807054962067613369843391126466876243826670912320630618960466754363333283990214876701185610336209279257297464371376877275213567269505856862920433254645737638116194430742698639075159723008948411114852086623584567932675235450547303781022025743991004960970371707760568455938054076272312901883375607333995255714868373427953287063316625915182156441705007315916099006438925820352415440565960249482786814435634016433280730233723257979784666759361822750529476875954909643933446716449805822598814432781837,
  1371155374404262918158201686283757604124690884374394813717314986356054250643950037592170503138948153820379515267993103657216451719493334372762955153568552713776862220285132203988400382724147039633611073296302649189455428682744478087614711745785052795961631863963817667087849983655899416895985376958225837394450220133368651401517882066420455596104204952417617706311992369208001856511602642866325631861159692846804153010857465743809920994495364433291752437891498909005830399048994310021053853876421405014549174483703257345869858955184457028654869101739926790403544609650933901668967843860581971056879739313296931627766101665562869843971542297442414067531502058857790308024248529514840415550342665738588732573940666360754175,
  6573158965149153922121870774453319228487793860750787783176694998867394899559642074222436174942762264385090225496372576415110956637930939367237421220144425239592131321600645739376207513072848382354607192690682479187368698803862921859235090787309101369020524894050617833382133591972861230766494483278729955918817938242578469972923536088331466793840289492808001625344602644345332032824052113628033359608608676880603680084037845498860362573356659840983380847112160542791797275495462550660705488508364423320057503039119275995611469042473114336827337618773951932173094388162896734581374256899471247875678959291160275748368332702462336564415985820990181761865138662564352827590760139916663742651831403607804453335134631215836683,
  2275681084865218213753932127436087062770912369978248626893958837206732443348223111629794970035904193372023492452301569570966953249305640640531350959825998821861944034220320885550432132385705602527351300912858138442259646556242923461891458245520135182186647048347659208952682142306779974912222929157423831134576875236994333638438858484064344069879562296863159549060801154574608093285947098285895858097396115740115827904198869747631858697423542675126077875740652582465313942750880711405572942932419921693704831381333593328924095212355264810469566926764165339482325995996585889666597667770535638057602227106388848241379996003638785818470800187103908291973191477392381224661436410607901744774637371375270111359064790630766669,
  746420504081139402904067263968271390307925349723396798471303620806348680542351126800293563924588464382253149520929487027445634870665437708107499875701496867543521027082606128616981228238194123028068389461660253554175710219259544494992689401700573850730952016690354789412263756323630083318046866735509563890502306045904545923858055289505007810232273609136241773040841651664663148834027013945001959983034536129294766192773496035024818601543200985831330430718851234551495966117334080592610358615624192942145716431477798044249667222373357936682602577080967805102029234321194964719791441313577709646879791495029629433023665049061676595728935557231625390614334166883295533927983503575375835809510840019737150343964999809103378,
  3174145523170358394151669294467611271584780416640917509708759344606517465557648761167703513852766307769405273997071897391373456784179555061988235025358560350297980616662716897530880597859372119969615648839403506225906297756493921056063860692906338459782217280293335984532870387485529457632681694672943471866393570760399177731338648332366507366761809868436180259012196599188105077128832511801227456621574436269928249430872613326352720185337059631653003157128155288324513899973075878322135448190686060563402393487771208233571474822449353566036180927740451895430412485261323693560386391604169734901289307566287723084778736503555137394253252568799266271928991017898856284824299552201501912491557445915511038871849128966643817,
  2872636995237660830038722276907897725500761741102715431266658467142976109428906355146480156697547973669518262688961170192747802755222139204963221431045627118766637577210202839457962244252381139697591070007227282990730627433967999849199156477815959590788981678607386675338084276018244399466012634189993193792960161498193435091425157293337269215008094443235947802614004361303692903015913322568554824954612914055838318397749783128843191990299505108344812575037799599865930272977533026483217679426141308080488070714528293060327470919843262799209328018703270364363058902746106520385442162115945651116693932461848073335269268662290824411306719060431597882066543297841217420312246521109333200824396728870023479081877899212878079,
  4087330310391171514077312736198991876555988038222298445393839207537998436326147649417718842497791550649502336227058038394993368720446954114265246893978376464580961940752485538052374304234725454650300058636547576303283423734412529333562202244083771800729407925800324375313024325683276077223333630815884987450767085888616144740787996468058167225992367345956617950916860550138150478817208815336974737937067591176284131862146022573787563817723385285307530129962746713644877529896308387335304349431657763733491527474129293372718467893022390977867060481994194031429271054208703692358572111234271567761256081037613533653741584247524968638248652856005810405210863791348459342248837607198017162504803684880324099681655386722738699,
  2207628853464657150885082939201119275283926210658383866692393658531278540473675606122111451309254720617670595644437803140107300199526693815709358576475609571060081653287329735423217778029813226624702495269342764623068297399375522367879996566290553220161528283928820655936491888994278201279064412599666283292552847509985637134565500351392697813058469010306723045292268446474424073815750333550421851776675593514398446999038210747218296649410428115999024710842607223906044874617885451176349189462026803015914225917002237216495743801516757575041840933432484866898103640608832177411230063609802040261596998276671370209143004999272580056941195471126587204115939649789447007278032594784742885285516127612737554773444242671109651,
  5001044926948832344331966597554653649940320247395512819451181649406971766712723994318457059768001361155699349518414122150744363964142175364008100540703096126507008900999445691216780566191205690341116582731706234619793149299409820207676607699528058033508580633384632786068975772818744386651122943013578730737100864489273307360737332377830530825979772732049319988339219999352809746567636272214733244859506468071671758838154625138975234638522512561558481332634095337301502718952359710370469654880491605288892931329453134932148789174073815856651514479643092585485882907550933903375782080494252995923940494137082499884385327380066437329478938599911287845127830004947222744387423849710520194022200739699751358301484497030605475,
  5460623740497849102049885396366020877503560062434468765692662634785085751806512730657322860031387956224690296977707865884931419634870133876349288655822576911943150097268656902944695967968027052608129601579306277810153738408803485464953456075389918953091606957422627166044753821049448621473305911088819108448931696664543041177120633620430461533851225662544934583942318887407723179906573276299520058994019398836369761453404036472980022977792482532189163748140479281584647650908837564932344095752999956584080665227935048076253654944855967644599388274081183937037334546898583880196624455623096265692987182782954082022205192231399277731018338918616705971648953793316627415310575953264470104012278282015175154298430707095326226,
  5888111421970379493758292338343976503619612428567800198166900154380123556933976929408518597304170786116123472525498868032697742824846083346642391983534284020008340580340406657246813160806085117107982993657450793995187662789176558476742208783913942024496870537603596213578417352372264288312745826324297586045659965478279700036997977662734369108046065582237325429810005965230873865696876996263107589893236492852919289007199700308867512572946658326850670498837406658275098307860051644279979673067663211614442193066033814463697809171491451358214253941058343504615611265412667512439035021469614019016241955647068057124664187898690656148729176240609418038270946397257730922422192012040223390997268628378757065034391324991992322,
  2135247116871895785999894223846693212873735022487712299861104239154451340984724885441234599589752754755703882471652722753938143229443770396640126409104113987213761547891297978970320115380704574049035794189852836677594032974687088386658960213848171338705459301799946053956281554201816199819554782354018814584531225929676301024141956777725010922593061313307893866505024478758949576544369310588007592326022516502416924189638139109696657992368453334264762423147383760914097044744179377050511348472083148708010723355773039240308087672951193523528763139190204340673492256569499345363285128297941336570430955458950752430406604182220404495705631730204903389246703428219179318189798049561027827990857588491502285050808132408930559,
  2447393847965567274207743572946529509278072745496588397705266152926305623921928500199680803101215220643272353003701654091559785898958006254481060489749140456455934631266450155621337839043471937526303297786870591271609680151587898323687371542565773108418073090432461743264690363093670416018980312646701968154489892510287774571748487447589901423884609274414604108645221164529438163095858135830002371963032463213267172545275892862720469170272318123234516728830386436647451360933704105232588100615030852167191561331808272089303039828961765820329893933354851359271680699498800081784701756298369138668596502725405924068201337183588311292616582838288717779520025292747554850463407442285906927477187519809970751396715471294295551,
  7261139914489472444112041428543279861184810975986269496098233563669001896119766358590392723049597284940065736862674288758671143802706979503285953860528715278696487365635015868109776870977599501180302753865968242950844780422161356329035504854765963321977600177002641273224786561501176893791325684950118715577237286721518069962652982564157335935673203662169873874922340714374696547112396762370024264361447628877701674637571411842983109130182724253090940406727736148153222999655658601572583558262132550737256041039922331888289585986198559028568226923695048771260547264862798836381925241692656047376642691061799682022840619402175441382302089787355209898196773469246415112107685847572557578699471712548136588259314477278842623,
  7695466345345302230436801536560683292294606028749295864275851838355050516030119978421297492693391823349490769211956605154581322003139872401352695798094450441956556811129461207108934220368315012626072921270196183789002411612525062681151374873696043604113889009624765079919721852867668005433280836470999624778610536930723909079486199285101797936642343502836792617410692793186687791193483593953810373348876074475066413719008587941812423223419790166829708115948816914575080451407690943052168537258081247265106893808927372711327615613180173483439739475819399611534067785785035408002574225961166157665372264377324229481696371191517721373905155512985027074833119488243359337320108049015660662941691398591615917130463060953547275,
  2112627898354016221606429707225026977274047679770379331085319442602538900501872217242695457411282862606647068509181452460027180807290284735212305599748637958651134143045391334655094340089417749048593097835119965915513799469204587697138533104863037019549788999055060403479128796266121761443130716979873212172940052822359647745886954176095932487587981015786689064509426843832239542783181133416428265016658110069959026307345992941663515107637927033539699610279626745301754020144682641049256970444853041010803367221954188989696250675708422130696044161056049877041851303877076170115994376880501058674124854966874880333471997372846487208992666800349650878497422274124566108567328043772849075794748716733973912828326566590430975,
  5767911069106015464716106415564940501792977403715227488498265904531876463031009300685452926594505805394865266216796748991924013432981043778873844124575056924980848703804987197571534723497679177257011025759997551471180691649815337451008014890565480025523116722426537504620922622512653290652074444565408483346768723124027333729701598941074792817365185700083904335743456259958205101155730626921195711936289837607860925296717852685248103999882713167583336740436723428976761253800791952659070173954504790586414306139680866186831228900742687598393733870455883943733058564811532360818324586390009662192848354099675705844123436323489313085845966839012392507366173698316331074806310420479468448377579293950816844385269405964503563,
  5953389572415700418701594280689367386940115584255214327630781770159951412296842283613614210473533902449844241249049598729372610757900295335766252586682029802164478157593066911927953696658746126903053182641355515530443198248463790142286181939496412909472352415062788093238745558299613877793019960327254745407322616077593416560099114045140268408786090538895952464942089262075601284077288982618926209027460443532547492853343424992079724698942384347562725139043624398430327908710773770434861127734552472630780210062890724924680354868451744463016442270987450837501257701718837708371603590657322142496895833596223900434334306576676258508219830445178292675743031992801278159937672956371501993293188015880675337211462223841782015,
  2356916704367498812010828483641369670343005075438904812240023123486054091084876966865825405173914493447268045638348092551197407888407195408503072350003852460559618673187519423596620974993494024116241800633562000437008732015188450355734216263942477220050345742805712896406487908677712478048615091854180749700045481874990186726107846457280285351057469920735428551175496802657277218044720550233561751103159804956211235619018848002051702078632486565788318781589991693174092286628014354147879881834522092463546019358316529505198201133576359840289370006474206878778839696666071220685609810987300008018823289327070102306698200975969192640720263157497195202268408288418740803453541288996767120957172013454590982366985243735872016,
  9975175996630558744424463855588770500342152447275291811178249602678235878793674274843070997230022004171855991637609447620450167806100971139436576209225974137446918062069027603879149781980716129186089279370192676961595064275048879589195267286786391730067474704661704697334679666852870628313039008243125978872487810259563781383496413227714280107727506558522325150102945078884710957667943968153851324122984025188488980715899435503505812708322356274679114335990223352010116600405427495987515794114488913530390691373244450796472398501240801954729062166010777868537872251791246753487697495780716662032792444377836005681283442010917944663305738548477753984005977068440033686137324181364753261442891382419709647198466240772453631,
  6057438554687957893659276728447342030520373216705602581215088554238932569835818039067011165145408557988035463158391580592676439536308063727928341127634031218630040871039753108409907385332681417132084296429907311115604165787666845363929457931771402513969918747445723743934172148387969541605685210161506834865662284217047205462551002074382669938334616692180163364582985010710210410260122425344806814493342345932098325842836104425948208188586052709043627777646189438003322298824370027000012606436009100988214324347333025762765579103332520527790162652307082940146999373826406354117144072657380344633256090779131833506980583224098600070734839597416673068830076293293757863547602381574130221094908962343051414146250733500537363,
  579037731254048500235008082076570928890169964759866002025519898463146660492449571126362302788392274798613920713745850724539707033506597642844865934115449196848040633444148677314212085983816661914577719942486326385950010948760943599300491357081497965808593284081668373254679101553563182109200514209761380219859299003443423229886404719166368502733288481411541779398812042701487715842715219108790761682495861017651060972457722100801979641236518862584724996622327755840676645443163927527707605917410367456580000530279941251140850928556878137550068356786657932218200484195288804081408133096721494417967005218777474454759265931207718047998125066214255391181097632430112763412713800494920872316292047561302322675040398665399551,
  2393107734440425580940074731317365216304739461535637118553043406485251519671738039832915024068522949873000887385958487882095722457261204884610609503978116854891926430499258878912764828413394538135131314593544979310962402773955144222452589966610681850348049974021287213791245815750651407034819047007906025824331707890202561031006229673146125820075028474910588615899161055106579077327502080938141174005852559279295025648477824457422431751552760337005033473117794886104593308035951349640481366824261386048838701844468943516921235509874897566258608413781740422427118188464103062259773616399317740669411466468307958535067779738817666067702468249983766813394277021026644054142123836941488281552569440957839696954240543888693247,
  5944342003647816257583637073980541531356922899158786550657960935743593031617151581613151120849209890905615807415509029106843349743650830207803979368953621864344555962868117518228201544242181393238485269034438208417206924295233777848178072255583354363141515917678726971243849529861784202841514575953289547669836872800903370605798693478540847218560471141343568953927309033962208198149038683536085645615730053622731255237870352568644335404332705130407992372468829008523346708193041182280919823212167338624669339643280556611451523832885411470118498828946692317942607248465687737772811622899651215213428547174142456896189656760494584239618574897651117612689078149251231990106757862747397471754204763026945358848220899378870783,
  12228343683610250261970210256153195907951476021520303999739500385725008433263019057240348005821073372360747368688648477605687976021343421842886022561133589236655770052475366041175592198919694603736181535117342300128252160485293262742196161198705086504005261103463987235450516930100489465557938270188197327857579489902703473111680728535188512762427902378908953697337755555465824772045998630310597985958898584859968451078189023992998382219164576320315595310959535470087452438678348342942419725931124966672813893187408113172546384273835868969962437047913458345271775460706764439104872975695130180980693392118038203886161894773790182034448859667991752329023478997821547882124241959147591660912160838646989430600618350429323263,
  5166237229929029622518162047418582242911326962195098209206542814421159884758489311519815189754351902524570774948057010116417783090956438966747462321535215636334509734568621640477500325205844797128939415943180989534943754877643503091766058556623184217033324059580231584441312773997286623924068159262362110291178679588005334528440097708334489043897560385414770700369521553598570612342691982127156746727492690359032581745158015276549444223946112227877106670843845741098090122084143331780507565994555077631126413544597532486895700256125404545009931497166970706999186815079762981921568414476483973352890097563873523269596393646040657617931086728802173766513758091246691752528564850736392147613095847996186394655596396122115723,
  4569087040345878269467443930380964799839866970529565156937074738473741337197563267443367651324245966300213533878438455155685543242847324183255036108031537793053169741235785428727148413876365709754380524139850289693279136585609195050406338836388429371327740991015528920427110059430372791288465455207379940818992563901629180299012983645957786140101809779029689787925012724910398870681714768340612282661060724361858783933387828806955178263416349453418267246621481943028646188007715138161946961474783144545398108516064538657711151338382647451672877613887379862295995956310379187878534980927520865989144274901865553901314294359870741477788476377225222891049290570415346259411104232712580567924069346311741227103472259460428293,
  289509722823091218225772060411087885644116587842030960480204833959585957446186076439416976941471121844450076439970148439921970141659788280115870266779439819846291477272949867643828247132153320427523537169243236616930006749829369960765612460041171751443265259222555617583011798951378866903085317075352772394247974936717846312024746237826634592061153530030422445242565854320732491660550372574318366486192418428875950154070118252349822691014598725727355854687036181694633192704154975491498563094580860353921328769280964826120965106757693328889609953088200348314327215927390960464533616190595849540739815625898612234026551465538634391815717956276417480431048451205985850203092281292582317930588457897530654840503187865408511,
  14055985408384520233812796077751432987845499507303848451384644221915655924680658007320697559927841438058877933572445695975543656502042252510197386661169685004212561917029006437063981943223382897723875573453990200061472004943204147712362564545032398920938654507571912150880045304118766915928935322241454025286047170363966137054487892969966963195437677238078913195157792486461143762629259046860994015949236413505545429517112048467405179122995742522038346418037358166924138654129693976398039894862723818374871872632312512165344222891616371591919910309104026565968385496776895430795671073073782153135779638301443918688223656294089155566623408621579701807000974299788641623952098266025397125209270422845639929931370588483092616,
  5424097658588176524397089862592220841951267469250894714342984493847662404814948242088294165494221222324263439187191403252953913676600251232276911148885209228040056762432926504896254198645029254091142238739104721927460576911822945462428217728633071502852102610501577253410147613824707033208346026265060166846119264957124108931132844968607240115108795894975669777721561057669098134002007108740817611973128377159165986128695650203542191991326851649675871053412246103386488953276530514110510369940033468299187938584694949585534267508536207292178200339087493562121475196681175888186351565300175888144533184551988648680817795616443391310195953242161552785964200731545924513123611714318740015990179268936343599697191753701137920,
  1144521133563006503443949029811488158577923851271959138690717646823791529708552737980685970045873000926482050376555346590038237145381351301640676399063087442624028473595119934513698891386084737342979929011727791343988851148252718860833540875909747788333208935796283131965411021398103770372883337507071744309966522546107495281727485049042125750260511388310254597621625082837566329443909939480663976319084531735179763284266476137020797623477607715629389115296689685422689438529154446198212747722693081191866423274837974511044548926017565563775222011325271057122506431015016045424892833329281600757418047693654154976327184522291563998761185927812894861853852404402229135021674693260866945650071340529473987033822161904894483,
  15394766892593639248444000575038956771289286065742024580904091567547376616303657889348912910573873484652326102165192984090068970602276420326259162066493663962597612799860593550271067521819203079355535164126731468065819203817357587264506636381393464349323369494862319806852792644017997761558273056352327749119971691355392119198557878002555325781640823149912814488926754725560422044085085259415223735393152204627299249259263514216042952914682106517646899817950487497102065206214113549529800388119645648541267815883245325613456518757718354737458372691954063247306413502706409305203837037660236879763385970798461033274957858243479212616227852275415866461365085604180279372888670978738763578774655133854104459519369556355265535,
  1510954275030759180197226158754307941977841117329066549235644230625635414351963171338265769207124537251840261217547899334753524547223426419135924153460696243995006773253096711314992519015855175708995116323735789378146319133840178443094299007505623475209609829263729389270686538914665667250760655068329007273438913486644414895570331262811291950091251689369183386787262087405359893574336435037605044423376335627209219632241283314028227737449241891739231300004064494482667702590205277308711807639828497431570049937979646757618138307782019612381301434614872961602752741999628106388530099879789846296914768430162003210941027724282769250370264461357160187235350967559838178468876259945411498903169164019656923118961618364222124,
  2583110372505061199759231348369736920401422367080825815587005602475912182189730005610347527291861404227123740033677840912575506584061978404596119639288076702475562267602162694116511093990463805428844704941039174008000148572745463845793536362542272655836749617101861052148392554155232763964916027145651991288488363796970464030896528491006705744232691807057532561021996132701734055784297376876424202143789772343175626183406426066053360476403420587627892759026773592396835015770075705553101952367724974400784688433084599036376011745854385972411567688448051771700776981938925447750548192106879496412278625702633206143168163396558330296804679229831628102253872261129936821439519129183310336609977544357052003337390428315012095,
  7274358691665237882640631566656926633458112367450739208449048189936526976261277788788515617817466955266502459143101775276380066639171377193828417068336877311838615165009580654936563586185731388709971732850903166887988944935496697237543388836585338356538716406583734583223492087304075043917503767077832416168671190878340114452446731106257197983185799971481961380050399923778451974172604745061084584101047291625953960611204797808687187810826640639000223990869840611440504128212589082607969362757500622881690949565945156964133435810017641261440059609380827813603291987795147466698600762828480880469471111459861443066722012097842741131778476253139446094536138628558783306943977909063434413804286312703037870702770915436794370,
  2044770458495040059934467613552504877498682653380896049493987184569179948147919811688701691479942246265704516924181500291805424496166971956816081373007505533006981659793725874576497404375275110987634223540791959819168306546110842943387694989645477860823538065856386510156367523849848430126863768156519245279034746114130135551590934787189857896333616893126424817088301469853103140883575134914006974749565044168107627829861968045830528629050107430450130020170881956193548147811323560625467995838083871977050271015845480225688436254251245780272197890012373514903177392997774293709445673521677287149657108301052511470594765863300733488619499998117816071660459552234920022285244124981406038559709438134535276778985944330958343,
  3017401519995489149621069454379537061081766642878155826094821020479586665130082232051160017743248627735522720960238906098659705726386271156599287677071655673898392847666755873564822927890893671939837213247494970448705225658469557364846841194596331222617734430982647685642768220450665342635838351954606814601088692837270182232184787895164609319016054100588047697150919697330667014977822575944746058443269030625616300463636027758570891647180821700304525442881417685884461666549714004551524047305096976788717257793858236961760482743461887000764993121073443282856414732503014890688674903549469824978385957072560536537933142150082259645471777254382635954751742612647704382404771717536562943495576712881857106119645230802065939,
  5908150690162894108940852196064127867664847036741228803887815946297616162181562148495436714909287832643378007418105953088143910019819694057889910273928727988574803220255252986851674272650288112372485146580145619087213926737568688722614969137834070364352383853158931403905010715841149377407374065431102217555168832883936106549859702071835336970296771349728884994346664059178103638439537589712882501731734957236122935464667851629903014431072068160017127986681161904304232307079763867953811528298304341149192093485155485709404399548634232473056198312831357322756918267197909735360876152617991716334954978070644727075891928953534465837904034604449656311305615314944358726029566986498230888253154109729940455686168366037579519,
  4840519280525265506288831167772707687323152496130523028740935164461769153518123697549153124899745660091282873007000294607719396796099400805998593615765008477534771969927648109201737123457920883118095441917332536697461614965054243200683219843471723692042010202165605693837688374935931024769812617883733144896245620786961232306684389792192012697753833308125906371228683131865376528191127869996455523097451711040215182208805617785391341132081447322570620796912514847048840474837397253965078591255475799885650614691169136896880521483154129031777462300890627044907183468617326433482739076450622679708505644177492345027524304965728810892144360787970057906759161584993958053342082093287830839559869612633391431825532392043422731,
  4989806861647802745020000763906616814600761718886547747910227364101478045019539981296018367941489234977573093702167795855369400847103470343843598259955428209626559885896308510533039305906948104706260510136824752024253135447934192494729005179862305827778391985029607630246002538955154792405324249194989686436317645947234238801871259166881574833175567571604453301840343748557621185632338458348098789355591891007956712105473760515726066543915739027095476056858063317036544029367479426857365389113390843312055866026542189920351398291813850773642612099553636994094896081737458087952056332928091356982390403999285697161857096555227761049765396101053813212764198100748067251616321308822866056129958997370476773607554782098372351,
  19457515885015312054280107414236800336723723730918708128695651313103377478150091084474935219984166295678399587871444240226395200849658141064524903724642539453171157408458838582198190247088685044113707940790382545028580367520594112677286560998104867942933009767212445187164007547334703760473554730052314782543609965885408673038057133834023582407606179208438414187503996997114042192093030427440309334075502302300181937477340876029726451701276766539931558886663161420903679135363545541915128371322186989499176693533070240082925600704258158445557907247966816019557548565383962601053491916320735159125067004085733238997625299457863066382587720583775793328782031385079820543257999173737357180218258218176618266212331650956952063,
  1583336362036664644790944487385580416079069039562100838290347524565263177446145650969987061594748643822698526661152343216103894141377824577259377633030060195262252138458832876380720396692824607699635151843298642583249060503775439282213310345228029742438959711558358736584190466890880086331808819983332174727457002675588354979193569406678238469946874826391629716784658104593934673980450978654218726542993686792389440860398953706586788657691907906472806752490180520137210769130602367224997791867176989907968733845634121581311448030875917709680443948347588452603238047285580424835261105916639769660592484062391383100564749087204067882585198205726254433762694389891426904381805569110496377690173515186537648171579465338674687,
  556418971129958978693008146235121947979224036074974473013623581732565730707556119269901994276286471639773289402687490153788691129047835878870598198120820559204221649384590481475447230460717184858655945166723443033031700323389068331211993907964271745444276088788430747059502694439434785965949513445753219935299154188608051109265564641693219710657913832473596186652474262482786508373223491529591001910134682515581940484038133255785133965200279857639309619041252143500006220993235194925020695047826944361479235924369408625234705494807472732590036741685985647161091273615532513812112025578456917485746919107189507919928737067295016938284092914397263157853338078215162223862683402262507601875190430483759785507922633765787647,
  2868114154618205316789310759027045038120440117613056374717795006119012328341996962130343427611863046463974964403005364450943816994937239272027548539303424492507537747068826385349266232259824867607294820931262288625839899915283842134633837013193262654559230964644550437785439206175279814935416346439312445281703999754803334383521484158450017581214753920178716495334558029139102643959432631453927548898458591359617827195930479603665507493011171390477168827685361611607760177028268856973206032074820540495483848796530699526074502055672585180144379438670294815224916167646414774708813626174906123234485691859428175316805570985190681085133386607859968155432743337788555526948278742285388319327781393314600239014353897097603583,
  21293993288742497852204264593840249165540519838180601049170575736484821552635573761371147360248108830301579963080168881671186162316379869600856982734768015768208618572790026689928078865688479924421945646673698419093455058164872110810826172412915589546017512130192175568232505646482674800522665031665202670816111455043289177000928055591063451277657206933618342979959169010796845327248764416697470128252556402625052289983409496792907320306861656445825171159516938303788734269925944001516660058321123585795358379937700662421059502775618084038794702503344841722713580901162510134397676020735517114880067002340405237232797716877424071801589489145197816700473317273260348619459475965849387806071340212386360422490954641194482200,
  5844817560774653576496992320208185600397525955498764963063969317349254103198525078444427107093812765816119073042501643617213409795469236136316979191683679736835687769007318446586339316336355982761534242381194708736497175144174245048706953669978561715688494007455754037241936245676373291141756402583288522311649986492968353491864109376360720168348126183130506286427022883728722825148925395346359500411298893648574206253949292508327644575265547958560653679317919874035013648122943896552643494368910878091615404520102190090633109591669547761642611539686766655979253030180794597343193058743971199113508025068634502121325297327900514404121211312939719769821477233910854221694756282698339376913687720566001873669152984515370499,
  7120547595820056228931092852382292014764767697426154105855156106583363841290266126527966498725387547986609682078754161793583250285853912759869057115641455893703052327732440036725047727428113740380744855039278323877129379608819364927276551515730087586425029457408206747601904158628576381096372336039257795568916785733040850068658453561304642281343194943236668125384515157540435990234044813974955189941384156728360192910425542219179595827067517149845577578860124203520534300661333406970353952794385172250678189444318386378926548264019087578389408038285195190124692044358661996485207420112236328439282956833211480372106497641472308749977029620781932128613026042937385959336593499256109116071257625007201562079357714163745300,
  22660431303209674750482197146354602274776089765918159426404085999480892737738013879976346419214533682139047245100863327329993976645205186411861811321991004444501264804207211614506059025229563761733482806609879799081210475719648897947342716955114786801208310199856022883174584900844702029022603078566612904889027920206067404496072361612145515057465428045675461885079149307772532466570413442757758773449161291424584214604611551984613804049144108798594618937858935140110961434788548701192310363551922025373541495605594324859717264767495444135853250038135171518673705580264537248689442395408595039264240262911604598070411571062770311952054456578750302427319539982074428768384015341723803375574674483044407847476314352779470339,
  3623599790678479622792205710259393138495416266228556134106390361212129291554486586624579330533522223227519838788619492206434144252765823337304679802484393737886730722371682705546426337881887457390162299434648526680218165995732045684492284739606702713700876237064747078785793260897240856450246996162681499555353608481949398515186957294185004338440519712110528292398939189235736312173370898647896938080704987153807762451499445580010124471854581194744413879739245030133774770985734041885141765403976181035824087878422782491539116828527909513913046202134684791360391717316864574505671039725550904269627522497803739564650161442719189736869592005585274094709482084031185816050581401748713701259622926901763002891176176698755584,
  3410978149637839862068902385841033993279639791053655619028732749623765886413769503250584698098342892785653278564848009932636380121785533979082565248171135928208918195110965896293384268570332803874642144938832366114700841936002763715049804427682717927714828411644263574083812286821862295120978278406672704444460334567008263265039273849771396924955138455950299782396098098509889596664387679254114482777195485751836695616339299096764637111593357335344968712936565190642731439592384027153930801457952633197664151068599752447466893802367735703164362679608957370562129068769289945595396344242553382655678781648786130599165877331256062819727944669340927530666023287458997754191607975942990231368933762380052290021553354509133311,
  6858163517634574176661394451191542863353278904887157669027808311179204448831010075265974204503169694328949974795019638166077925189267039120544369062426752394169274454705071802016666455046970853373382173264936116238085282405395947423477981241535627622314230655695711221762599532801172921166012151085955556034687425503402828154187518758461540431230750035691965446513592587345015362805701014558256689778105446692161259200578271522019719668346483694633990194629025335542032152664802519494449879204116743007214858258880443313843549652113691365122279243393086909758548810561567120766271504605307185432448088887562681883675384505330967171716802782502039666368461541375396372527259075219098320149782052720540905815329409832516095,
  7125071595935608767861060474370634187628034034353650289483770219184938594181026874277970437975645713874897273795968811491058052241047058954780556317708124716878381618545190062171869793135685790467599798330089421210104736047390652678323634781349240225753689947590033341851489945994506690221089558908386537262566795677545573669621779258917703360385578085713760027376127306525517120540704481831955810808385331472093331618310238722109300200593632299685470685802870311576787340658618437629722565033770502361075669387118855867634808437215427652880801860565727336246773398936461053178884729740474592255005924247109403060141733607885395459515724037057983639985053736325621447070555795059212382392248613452962459854910678279435798,
  7287930772868906534283690059325154527323796892675513090479852335131682898714137058286640198021133748072210790238241264245562146981826917630030706351378512369912416006102520069696852707512372695143929343889844688692808395288043038921970221612395808512883538583150305639216954078980737094731288460181122074860240101425163626175931993390596077523713013436602298301953282284763140851341241653386050562613000883099282038846422337910666707432963953461421075757892181779625018000185139178356087068399589693104511738540802765747727688123732568371920146453814068269132431568508207815648573564202280823964744878136407740074715554701390025672631900108972455509657532927263566248009606058677175774048593793725035826269016885478890003,
  25338505428503959126428867913966004718425729110263368252248887200823849447566826635899071840781391284282405747339856103461618143110007751997956121257789307246793233919298251015266089736413132205305734475369674200083945592367016762300412996327867653708377309161079893903892521420141735609265124232505009311785885561533479171386990723698453087457106877777913516991439225636252739458121098259218511027940812082328751152666552629158127624166270679553283058427075458943352943538957251142462621393892124999575001611688554407530851041283240986604301090563510748678495745980953458055330051517209357269939203630591505828304498010835778269255279294854670120515414846512411268892270629418942226402329371256665349898166795834042194431,
  9068654200657294720091416904205235056224515897276294936849020986341425407115474475580936627792702106157549961011921678394112019520551412794690374455868963550374202151664488664741070066068360937286768033548670205007346593252808306638172216040446473246723408283299583]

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
private theorem frames_checked : check valid 0 1656 = true := by
  decide +kernel

theorem frame_valid {k : ℕ} (hk : k < 1656) : (frame k).Valid :=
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
      decide (k < 1656) && ((S &&& footMask (frame k)) == S)

private theorem universe_bit {j : ℕ} (hj : j ∈ I) : universeMask.testBit j = true := by
  rw [universeMask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  exact mem_range.mp hj

private theorem walk_sound (F : Finset ℕ) (sub : F ⊆ I)
    (meet : ∀ i ∈ F, ∀ j ∈ F, (row i ∩ row j).Nonempty)
    {n p S : ℕ} (ok : walk n p S = true) (inside : ∀ j ∈ F, S.testBit j = true) :
    ∃ k < 1656, F ⊆ (frame k).foot := by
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
    ∃ k < 1656, F ⊆ (frame k).foot :=
  walk_sound F sub meet tree_checked (fun _ hj => universe_bit (sub hj))

theorem coverage (eval : Frame → Bool) (checked : ∀ k < 1656, eval (frame k) = true) :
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
theorem checked1470 : Cover.check eval 1470 186 = true := by decide +kernel

end Summit.Gale

-- Intersect
namespace Summit
open Finset

namespace Gale
theorem tested (k : ℕ) (hk : k < 1656) : eval (Cover.frame k) = true := by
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
