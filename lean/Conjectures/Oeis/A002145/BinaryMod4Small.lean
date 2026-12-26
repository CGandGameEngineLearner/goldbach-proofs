import Mathlib
import Conjectures.Oeis.A002145.BinaryMod4Core

namespace A002145Bin

def smallOffsets : List ℕ := [0, 3, 2, 6, 8, 14, 17, 9, 26, 12, 23, 27, 47, 21, 33, 38, 44, 24, 86, 77, 36, 59, 42, 72, 48, 56, 101, 92, 98, 57, 66, 96, 63, 107, 78, 188, 83, 87, 114, 134, 191, 164, 111, 69, 192, 104, 99, 152, 113, 206, 153, 162, 149, 167, 212, 129, 126, 143, 141, 176, 68, 248, 233, 138, 147, 159, 189, 257, 182, 201, 252, 218, 251, 213, 329, 344, 174, 204, 168, 231, 198, 311, 266, 276, 237, 281, 278, 287, 243, 362, 219, 254, 294, 387, 401, 299, 302, 413, 386, 324, 272, 443, 261, 306, 234, 303, 339, 371, 321, 308, 471, 402, 356, 492, 273, 398, 318, 422, 416, 404, 323, 357, 464, 369, 437, 264, 423, 482, 372]

def smallOffsetsOk : List ℕ → Bool
  | [] => true
  | a :: xs => ExactBinary.sieveBits.testBit (2 * a + 1) && smallOffsetsOk xs

theorem smallOffsetsOk_sound : ∀ xs : List ℕ, smallOffsetsOk xs = true → ∀ a ∈ xs, (4 * a + 5).Prime
  | [], _, _, h => nomatch h
  | a :: xs, h, b, hb => by
    rw [smallOffsetsOk, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · simpa [show 2 * (2 * b + 1) + 3 = 4 * b + 5 by omega] using ExactBinary.sieve_sound (2 * b + 1) h.1
    · exact smallOffsetsOk_sound xs h.2 b hb'

theorem smallOffsets_prime : ∀ a ∈ smallOffsets, (4 * a + 5).Prime :=
  smallOffsetsOk_sound smallOffsets (by decide +kernel)

def shiftOr (sl : ℕ) (shift : ℕ) (acc : ℕ) : ℕ :=
  if shift ≤ 14 then acc ||| (sl >>> (2 * (14 - shift))) else acc ||| (sl <<< (2 * (shift - 14)))

def coverSmall (sl : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | a :: as, acc => coverSmall sl as (shiftOr sl a acc)

theorem coverSmall_hit {sl i : ℕ} {xs : List ℕ} {acc : ℕ}
    (h : (coverSmall sl xs acc).testBit i = true) :
    acc.testBit i = true ∨ ∃ a ∈ xs, 2 * a ≤ i + 28 ∧ sl.testBit (i + 28 - 2 * a) = true := by
  induction xs generalizing acc with
  | nil => exact Or.inl h
  | cons a xs ih =>
    change (coverSmall sl xs (shiftOr sl a acc)).testBit i = true at h
    rcases ih h with hacc | ⟨b, hb, hle, hbit⟩
    · unfold shiftOr at hacc
      split_ifs at hacc with ha
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftRight] at hacc
        rcases hacc with hacc | hbit
        · exact Or.inl hacc
        · refine Or.inr ⟨a, List.mem_cons_self, by omega, ?_⟩
          rwa [show i + 28 - 2 * a = 2 * (14 - a) + i by omega]
      · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hacc
        rcases hacc with hacc | ⟨hle, hbit⟩
        · exact Or.inl hacc
        · refine Or.inr ⟨a, List.mem_cons_self, by omega, ?_⟩
          rwa [show i + 28 - 2 * a = i - 2 * (a - 14) by omega]
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hle, hbit⟩

def checkSmallChunk (lo w : ℕ) : Bool :=
  let base := if lo < 750 then 0 else lo - 750
  let off := lo - base
  let sl := (ExactBinary.sieveBits >>> (2 * base + 1)) &&& FourPrime.lowMask (2 * (w + off + 16))
  let mask := evenMask w
  (((coverSmall sl smallOffsets 0) >>> (2 * off)) &&& mask) == mask

theorem checkSmallChunk_sound {lo w : ℕ} (hw : 2 * w ≤ 2 ^ 24) (hchk : checkSmallChunk lo w = true) :
    Covered1 (66 + 4 * lo) (66 + 4 * (lo + w)) := by
  simp only [checkSmallChunk, beq_iff_eq] at hchk
  intro m hm hml hmu
  let r := (m - (66 + 4 * lo)) / 4
  have hr : r < w := by dsimp [r]; omega
  have hmeq : m = 66 + 4 * (lo + r) := by dsimp [r]; omega
  let base := if lo < 750 then 0 else lo - 750
  let off := lo - base
  have hbase_le : base ≤ lo := by dsimp [base]; split_ifs <;> omega
  have hbit := congrArg (fun z : ℕ => z.testBit (2 * r)) hchk
  rw [Nat.testBit_and, evenMask_testBit hr hw, Bool.and_true, Nat.testBit_shiftRight] at hbit
  rcases coverSmall_hit hbit with h0 | ⟨a, ha, hle, hsb⟩
  · simp at h0
  · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hsb
    have hq_prime := ExactBinary.sieve_sound _ hsb.1
    have hp_prime := smallOffsets_prime a ha
    refine ⟨4 * a + 5, 2 * (2 * base + 1 + (2 * off + 2 * r + 28 - 2 * a)) + 3,
      hp_prime, by omega, hq_prime, by omega, by omega⟩

def checkSmallRun (sb : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, w :: ws =>
    let base := if lo < 750 then 0 else lo - 750
    let off := lo - base
    let sl := (sb >>> (2 * base + 1)) &&& FourPrime.lowMask (2 * (w + off + 16))
    let mask := evenMask w
    ((((coverSmall sl smallOffsets 0) >>> (2 * off)) &&& mask) == mask) &&
      decide (2 * w ≤ 2 ^ 24) && checkSmallRun sb (lo + w) ws

theorem checkSmallRun_sound {lo : ℕ} {ws : List ℕ}
    (h : checkSmallRun ExactBinary.sieveBits lo ws = true) :
    Covered1 (66 + 4 * lo) (66 + 4 * (lo + ws.sum)) := by
  induction ws generalizing lo with
  | nil => intro m _ hl hu; simp at hu; omega
  | cons w ws ih =>
    rw [checkSmallRun, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 : Covered1 (66 + 4 * lo) (66 + 4 * (lo + w)) :=
      checkSmallChunk_sound h.1.2 (by simpa [checkSmallChunk] using h.1.1)
    have h2 : Covered1 (66 + 4 * (lo + w)) (66 + 4 * (lo + w + ws.sum)) := ih h.2
    simpa [List.sum_cons, Nat.add_assoc] using h1.join h2

theorem small_all : Covered1 66 31457286 := by
  have h : checkSmallRun ExactBinary.sieveBits 0 [983040, 983040, 983040, 983040, 983040, 983040, 983040, 983025] = true := by
    decide +kernel
  simpa using checkSmallRun_sound h

end A002145Bin
