import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Core

namespace F.Run
open Finset

def lowDigits (d : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, 2^(192*j) * d j

theorem low_bound (d : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, d j < 2^192) :
    lowDigits d n < 2^(192*n) := by
  induction n with
  | zero => simp [lowDigits]
  | succ n ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := Nat.mul_le_mul_left (2^(192*n)) (Nat.succ_le_of_lt (h n (by omega)))
    rw [Nat.mul_succ] at h₂
    rw [lowDigits,sum_range_succ,← lowDigits,Nat.mul_succ 192 n,pow_add]
    omega

theorem low_bit (d : ℕ → ℕ) (n : ℕ) (h : ∀ j < n, d j < 2^192) (i : ℕ) (hi : i < n) :
    (lowDigits d n).testBit (192*i+191) = (d i).testBit 191 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h₁ : ∀ j < n, d j < 2^192 := fun j hj => h j (by omega)
    rw [lowDigits,sum_range_succ,← lowDigits,add_comm _ (2^(192*n) * d n),
      Nat.testBit_two_pow_mul_add (d n) (low_bound d n h₁)]
    by_cases g : i < n
    · rw [ite_eq_left (by omega)]
      exact ih h₁ g
    · have he : i = n := by omega
      subst i
      rw [ite_eq_right (by omega),show 192*n + 191 - 192*n = 191 by omega]

theorem lane_bit_at {Z : ℕ → ℤ} (hZ : ∀ j ∈ range 184, |Z j| < (2:ℤ)^190)
    {i : ℕ} (hi : i ∈ range 184) (h0 : Z i = 0)
    (t : ℤ) (ht : 2^191 - 1 ≤ t) (ht' : t ≤ 2^191) :
    (lane Z + t * col).toNat.testBit (192*i+191) = t.toNat.testBit 191 := by
  let d := fun j => (Z j + t).toNat
  have hd : ∀ j ∈ range 184, 0 ≤ Z j + t ∧ Z j + t < (2:ℤ)^192 := by
    intro j hj
    obtain ⟨hl,hu⟩ := abs_lt.mp (hZ j hj)
    omega
  have he : lane Z + t * col = (lowDigits d 184 : ℤ) := by
    unfold col lane lowDigits
    rw [Finset.mul_sum,← Finset.sum_add_distrib,Nat.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    dsimp [d]
    rw [Int.toNat_of_nonneg (hd j hj).1]
    ring
  rw [he,Int.toNat_natCast,low_bit d 184 _ i (mem_range.mp hi)]
  · simp [d,h0]
  · intro j hj
    have hj' := hd j (mem_range.mpr hj)
    dsimp [d]
    omega

theorem bit {Z : ℕ → ℤ} (hZ : ∀ i ∈ range 184, |Z i| < (2:ℤ)^190)
    {i : ℕ} (hi : i ∈ range 184) (h0 : Z i = 0) :
    (diff (lane Z)).testBit (192*i+191) = true := by
  rw [diff,Nat.testBit_xor,lane_bit_at hZ hi h0 (2^191) (by omega) le_rfl,
    lane_bit_at hZ hi h0 (2^191-1) le_rfl (by omega)]
  decide +kernel

end F.Run
