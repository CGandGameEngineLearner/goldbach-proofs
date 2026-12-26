import Conjectures.TriangleLogSaving.Oe02.BridgeMap

/-! A parity check for 171-lane vectors, reduced by eight XOR shifts. -/
namespace OE.Bridge
open Finset JG13KPrime

def squash (z : ℕ) : ℕ → ℕ
  | 0 => z
  | n+1 => let y := squash z n
           y ^^^ (y >>> (2^n))

lemma dig_xor (z w x : ℕ) : dig (z ^^^ w) x = dig z x + dig w x := by
  unfold dig
  rw [Nat.testBit_xor]
  cases z.testBit x <;> cases w.testBit x <;> decide

lemma dig_and (z w x : ℕ) : dig (z &&& w) x = dig z x * dig w x := by
  unfold dig
  rw [Nat.testBit_and]
  cases z.testBit x <;> cases w.testBit x <;> decide

lemma dig_shift (z m x : ℕ) : dig (z >>> m) x = dig z (m+x) := by
  unfold dig
  rw [Nat.testBit_shiftRight]

lemma squash_bits (z n i : ℕ) :
    dig (squash z n) i = ∑ x ∈ range (2^n), dig z (i+x) := by
  induction n generalizing i with
  | zero => simp [squash]
  | succ n ih =>
    rw [squash, dig_xor, dig_shift,ih,ih,pow_succ,mul_two,sum_range_add]
    congr 1
    exact sum_congr rfl fun x _ => congrArg (dig z) (by omega)

lemma squash_sum (z : ℕ) (hz : z < 2^171) :
    dig (squash z 8) 0 = ∑ x ∈ D, dig z x := by
  rw [squash_bits]
  simp only [Nat.zero_add]
  symm
  apply sum_subset
  · exact range_mono (by decide : 171 ≤ 2^8)
  · intro i _ hi
    have hl : 171 ≤ i := le_of_not_gt (fun h => hi (mem_range.mpr h))
    have hh := Nat.testBit_lt_two_pow (hz.trans_le (pow_le_pow_right₀ (by decide) hl))
    simp [dig,hh]

def quiet (z : ℕ) : Bool := !(squash z 8).testBit 0

lemma quiet_spec {z : ℕ} (hz : z < 2^171) (he : quiet z = true) :
    ∑ x ∈ D, dig z x = 0 := by
  rw [←squash_sum _ hz]
  have h : (squash z 8).testBit 0 = false := by simpa [quiet] using he
  simp [dig,h]

lemma even_check : rangeAll 16 (fun a => quiet (T a)) = true := by decide +kernel

def orth (a j : ℕ) := quiet (T a &&& colMask j)

lemma orth_check : rangeAll 16 (fun a => rangeAll 166 (orth a)) = true := by decide +kernel

lemma even {a : ℕ} (ha : a < 16) : ∑ x ∈ D, dig (T a) x = 0 :=
  quiet_spec (T_small _ ha) ((rangeAll_eq_true_iff _ _).mp even_check a ha)

lemma orthogonal {a j : ℕ} (ha : a < 16) (hj : j < 166) :
    ∑ x ∈ D, dig (T a) x * dig (colMask j) x = 0 := by
  have h : quiet (T a &&& colMask j) = true := (rangeAll_eq_true_iff _ _).mp
    ((rangeAll_eq_true_iff _ _).mp orth_check a ha) j hj
  have hz : T a &&& colMask j < 2^171 :=
    lt_of_le_of_lt Nat.and_le_left (T_small _ ha)
  simp only [←dig_and]
  exact quiet_spec hz h

end OE.Bridge
