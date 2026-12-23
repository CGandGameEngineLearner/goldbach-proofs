import Conjectures.TriangleLogSaving.Jd03.Masks
import Conjectures.TriangleLogSaving.Jr06

/- SPDX-License-Identifier: Apache-2.0
Relate the transposed tape to alkaid910's JR06 rows. The new point is
absent from each of the nine rows before the modification. -/

open Finset
open JRSeven (D I q cut)
namespace JD03

def bits (i : ℕ) := C28.rb i ||| (if missing.testBit i then 2^81 else 0)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
lemma tape_eq : ∀ x ∈ D, JRSeven.encode x (List.range 6) = Puncture.mask (C28.cols x) := by
  decide +kernel

lemma bit_eq {i x : ℕ} (hi : i ∈ I) (hx : x ∈ D) :
    (JRSeven.encode x (List.range 6)).testBit i = (C28.rb i).testBit x := by
  rw [tape_eq x hx]
  apply Bool.eq_iff_iff.mpr
  rw [Puncture.mark, ← List.mem_toFinset]
  change i ∈ C28.points x ↔ C28.hit x i
  rw [← C28.point_eq hx, C28.traceCol, mem_filter]
  exact and_iff_right (show i ∈ Puncture.I from hi)

lemma side_bit {i x : ℕ} (hi : i ∈ I) (hx : x ∈ D) :
    side i x = (bits i).testBit x := by
  unfold side column bits
  rw [Nat.testBit_or, bit_eq hi hx, Nat.testBit_or]
  by_cases h : x = 81
  · subst x
    rw [ite_eq_left (rfl : (81 : ℕ) = 81)]
    cases missing.testBit i <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Nat.testBit_two_pow_self]
  · rw [ite_eq_right h, Nat.zero_testBit]
    split
    · rw [Nat.testBit_two_pow_of_ne (Ne.symm h)]
    · rw [Nat.zero_testBit]

lemma old_entry {i x : ℕ} (hi : i ∈ I) (hx : x ∈ D) (h : x ≠ 81 ∨ i ∉ B) :
    side i x = true ↔ x ∈ C28.R i := by
  rw [side_bit hi hx, bits, Nat.testBit_or, Bool.or_eq_true, C28.bit hi]
  by_cases hb : missing.testBit i = true
  · have hn := h.resolve_right (not_not.mpr (mem_filter.mpr ⟨hi,hb⟩))
    rw [ite_eq_left hb, Nat.testBit_two_pow_of_ne (Ne.symm hn)]
    simp
  · simp [hb]

lemma at_center {i : ℕ} (hi : i ∈ B) : side i 81 = true := by
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  rw [side_bit hi (by decide : 81 ∈ D)]
  rw [bits, ite_eq_left hb, Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true]

set_option maxRecDepth 8192 in
lemma was_absent : ∀ i ∈ B, (C28.rb i).testBit 81 = false := by decide +kernel

-- Encode the actual cuts including their orientation, so distinct tags
-- imply distinct masks even when taking complements is permitted.
def tag (i : ℕ) :=
  let universeBits := Puncture.mask (List.range 171)
  (bits i ^^^ (if flips.testBit i then universeBits else 0)) &&& universeBits

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
lemma distinct_tags : (I.image tag).card = I.card := by decide +kernel

lemma tag_iff {i : ℕ} (hi : i ∈ I) (x : ℕ) :
    (tag i).testBit x = true ↔ x ∈ D ∧ q x ∈ cut (M i) := by
  simp only [tag, Nat.testBit_and, Bool.and_eq_true, Puncture.mark, List.mem_range]
  rw [and_comm, D, mem_range]
  refine and_congr_right fun hx => ?_
  have h : x ∈ D := mem_range.mpr hx
  have hw : (Puncture.mask (List.range 171)).testBit x = true :=
    (Puncture.mark _ _).mpr (List.mem_range.mpr hx)
  rw [read i x h, side_bit hi h, Nat.testBit_xor]
  cases flips.testBit i <;> cases (bits i).testBit x <;> simp [hw]

lemma inj_M : Set.InjOn M (↑I : Set ℕ) := by
  intro i hi j hj e
  apply injOn_of_card_image_eq distinct_tags hi hj
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [tag_iff hi, tag_iff hj, e]

lemma size_H : H.card = 175 := by rw [H, card_image_of_injOn inj_M, I, card_range]

end JD03
