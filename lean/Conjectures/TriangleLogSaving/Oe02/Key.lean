import Conjectures.TriangleLogSaving.Oe02.KeyData
import Conjectures.TriangleLogSaving.Oe02.ModelBase

/-!
Each row key contains the seven row checks and six intersection parities.
The fourth parity uses three classes together so it vanishes on C, just
as each of the other five does.
-/
namespace OE
open Finset JG13KPrime

namespace Projection

private def mask (j : ℕ) : ℕ :=
  if j = 3 then (F 3 ^^^ F 5 ^^^ F 6) else if j = 5 then F 7 else F j

private def pairing (z w : ℕ) : ZMod 2 := ∑ x ∈ D, dig z x * dig w x

private lemma pairing_wt (z w : ℕ) : pairing z w = (wt (z &&& w) : ZMod 2) := by
  simp only [pairing, ← Bridge.dig_and, dig_wt]

private lemma left_sum (u v w : ℕ) :
    pairing (u ^^^ v) w = pairing u w + pairing v w := by
  simp only [pairing, Bridge.dig_xor, add_mul, sum_add_distrib]

private lemma right_sum (u v w : ℕ) :
    pairing u (v ^^^ w) = pairing u v + pairing u w := by
  simp only [pairing, Bridge.dig_xor, mul_add, sum_add_distrib]

private lemma pairing_fold (l : List ℕ) (hn : l.Nodup) (w : ℕ) :
    pairing (fold G l) w = ∑ i ∈ l.toFinset, pairing (G i) w := by
  unfold pairing
  simp_rw [dig_fold G l hn, sum_mul]
  rw [sum_comm]

private def productBit (z j : ℕ) := (Bridge.squash (z &&& mask j) 8).testBit 0

private def checkMask (j : ℕ) : Bool :=
  decide (mask j < 2^171) && (productBit (T 1) j == (10 : ℕ).testBit j) &&
    rangeAll 8 (fun c => !productBit (C c) j)

private theorem masks_ok : rangeAll 6 checkMask = true := by decide +kernel

private lemma mask_ok {j : ℕ} (hj : j < 6) :
    mask j < 2^171 ∧ productBit (T 1) j = (10 : ℕ).testBit j ∧
      ∀ c < 8, productBit (C c) j = false := by
  have h := (rangeAll_eq_true_iff 6 _).mp masks_ok j hj
  simpa only [checkMask, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    rangeAll_eq_true_iff, Bool.not_eq_true', and_assoc] using h

private lemma product_spec (z : ℕ) {j : ℕ} (hj : j < 6) :
    pairing z (mask j) = if productBit z j then 1 else 0 := by
  have h : z &&& mask j < 2^171 := lt_of_le_of_lt Nat.and_le_right (mask_ok hj).1
  change pairing z (mask j) = dig (Bridge.squash (z &&& mask j) 8) 0
  rw [Bridge.squash_sum _ h]
  simp only [Bridge.dig_and, pairing]

private def checkKey (i : ℕ) : Bool :=
  ((key i >>> 6) == ep i % (2^7)) &&
    rangeAll 6 fun j => (key i).testBit j == productBit (G i) j

set_option maxRecDepth 8192 in
private theorem keys_ok : rangeAll 175 checkKey = true := by decide +kernel

private lemma key_ok {i : ℕ} (hi : i < 175) :
    (key i >>> 6) = ep i % (2^7) ∧ ∀ j < 6, (key i).testBit j = productBit (G i) j := by
  have h := (rangeAll_eq_true_iff 175 _).mp keys_ok i hi
  simpa only [checkKey, Bool.and_eq_true, beq_iff_eq, rangeAll_eq_true_iff] using h

lemma high {l : List ℕ} (hb : ∀ i ∈ l, i < 175) :
    fold key l >>> 6 = fold ep l % (2^7) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    change (key a ^^^ fold key t) >>> 6 = (ep a ^^^ fold ep t) % (2^7)
    rw [Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow,
      (key_ok (hb a (List.mem_cons_self ..))).1,
      ih (fun i hi => hb i (List.mem_cons_of_mem _ hi))]

private lemma low {l : List ℕ} (hn : l.Nodup) (hb : ∀ i ∈ l, i < 175)
    {j : ℕ} (hj : j < 6) :
    dig (fold key l) j = pairing (fold G l) (mask j) := by
  rw [dig_fold key l hn, pairing_fold l hn]
  apply sum_congr rfl
  intro i hi
  rw [product_spec _ hj, dig, (key_ok (hb i (List.mem_toFinset.mp hi))).2 j hj]

private lemma same_mask {z : ℕ} (hw : ∀ i < 8, wt (z &&& F i) = wt (T 1 &&& F i))
    {j : ℕ} (hj : j < 6) : pairing z (mask j) = pairing (T 1) (mask j) := by
  have h (i : ℕ) (hi : i < 8) : pairing z (F i) = pairing (T 1) (F i) := by
    rw [pairing_wt, pairing_wt, hw i hi]
  unfold mask
  split
  · simp only [right_sum, h 3 (by decide), h 5 (by decide), h 6 (by decide)]
  · split
    · exact h 7 (by decide)
    · exact h j (by omega)

lemma low_eq {l : List ℕ} (hn : l.Nodup) (hb : ∀ i ∈ l, i < 175) (c : ℕ) (hc : c < 8)
    (hw : ∀ i < 8, wt ((fold G l ^^^ C c) &&& F i) = wt (T 1 &&& F i))
    {j : ℕ} (hj : j < 6) : dig (fold key l) j = dig 10 j := by
  have hz : pairing (C c) (mask j) = 0 := by
    rw [product_spec _ hj, (mask_ok hj).2.2 c hc]
    rfl
  have h := same_mask hw hj
  rw [left_sum, hz, add_zero, product_spec (T 1) hj, (mask_ok hj).2.1] at h
  exact (low hn hb hj).trans h

end Projection

theorem key_eq {l : List ℕ} (hn : l.Nodup) (hb : ∀ i ∈ l, i < 175) (he : fold ep l = 0)
    (c : ℕ) (hc : c < 8)
    (hw : ∀ i < 8, wt ((fold G l ^^^ C c) &&& F i) = wt (T 1 &&& F i)) :
    fold key l = 10 := by
  apply dig_ext
  intro j
  by_cases hj : j < 6
  · exact Projection.low_eq hn hb c hc hw hj
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hj)
    rw [← Bridge.dig_shift, ← Bridge.dig_shift, Projection.high hb, he]
    rfl

end OE
