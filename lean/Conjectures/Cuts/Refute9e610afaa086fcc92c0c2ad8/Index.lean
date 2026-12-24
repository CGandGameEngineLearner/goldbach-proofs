
import Conjectures.TriangleLogSaving.Jg11.Decoder

/- SPDX-License-Identifier: Apache-2.0
The rank map used in KC01 is the inverse of JR11Code.q on the 171 points.
This also handles the optional complement in the formulation of KC01. -/

namespace KCOneIndex
open Finset PhaseRows JR11Code

noncomputable section

def idx (r : ℕ) := (rowset.filter fun y => y < r).card

lemma leftInv (x : ℕ) (hx : x ∈ D) : idx (q x) = x := by
  have sub : range x ⊆ D := range_mono (mem_range.mp hx).le
  have e : (rowset.filter fun y => y < q x) = (range x).image q := by
    ext r
    constructor
    · intro hr
      obtain ⟨h,lt⟩ := mem_filter.mp hr
      rw [← imageQ] at h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      refine mem_image.mpr ⟨y,mem_range.mpr ?_,rfl⟩
      rcases lt_trichotomy y x with a | a | a
      · exact a
      · exact (lt.ne (congrArg q a)).elim
      · exact (not_lt_of_ge (JG11.incQ x hx y hy a).le lt).elim
    · intro hr
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
      exact mem_filter.mpr ⟨(points y (sub hy)).2, JG11.incQ y (sub hy) x hx (mem_range.mp hy)⟩
  unfold idx
  rw [e, card_image_of_injOn, card_range]
  exact fun _ hy _ hz eq => JR11Code.distinct (sub hy) (sub hz) eq

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
lemma encoded {A : ℕ → Finset ℕ} {sw : ℕ} {cols : List (ℕ × ℕ)}
    (hc : Correct cols) (ht : Coded A sw cols) (hs : ∀ j, A j ⊆ D)
    (j : ℕ) (hj : j ∈ range 175) :
    ∃ V ∈ (range 169).powerset, (cut V).image idx = A j ∨
      (cut V).image idx = D \ A j := by
  refine ⟨PhaseRows.mask j cols,mem_powerset.mpr (allowed hc j),?_⟩
  have e : (cut (PhaseRows.mask j cols)).image idx =
      if sw.testBit j then D \ A j else A j := by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      have hq := (mem_filter.mp hp).1
      rw [← imageQ] at hq
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
      rw [leftInv _ hy]
      have hy' := (faithful hc ht j (mem_range.mp hj) y hy).mp hp
      split <;> rename_i h <;> simp only [h, ↓reduceIte] at hy'
      · exact mem_sdiff.mpr ⟨hy,hy'⟩
      · exact hy'
    · intro hx
      have hd : x ∈ D := by
        split at hx
        · exact (mem_sdiff.mp hx).1
        · exact hs j hx
      refine mem_image.mpr ⟨q x,(faithful hc ht j (mem_range.mp hj) x hd).mpr ?_,leftInv x hd⟩
      split <;> rename_i h <;> simp only [h, ↓reduceIte] at hx
      · exact (mem_sdiff.mp hx).2
      · exact hx
  rw [e]
  split <;> simp

end
end KCOneIndex
