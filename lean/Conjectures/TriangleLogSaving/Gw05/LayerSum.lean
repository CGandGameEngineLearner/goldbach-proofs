import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Geometry
import Conjectures.TriangleLogSaving.Gw05.Layers
import Conjectures.TriangleLogSaving.Gw05.Moments

namespace GW5
open Finset

set_option maxHeartbeats 500000 in
set_option maxRecDepth 4096 in
theorem total_X : total X = 2009672511 := by
  rw [total, X, List.sum_toFinset _ xsNodup] <;> decide +kernel

private theorem layerBuckets {Y Z : Finset ℕ}
    (hy : ∀ y ∈ Y, y % 3 = 0) (hz : ∀ z ∈ Z, z % 3 = 1) :
    (∀ x ∈ Y ∪ Z, x % 3 ≤ 1) ∧ zeroPart (Y ∪ Z) = Y ∧ onePart (Y ∪ Z) = Z := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with h | h
    · exact (hy x h).le.trans (by decide)
    · exact (hz x h).le
  · ext x
    rw [zeroPart, mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, he⟩
      · exact h
      · have := hz x h
        omega
    · exact fun h => ⟨Or.inl h, hy x h⟩
  · ext x
    rw [onePart, mem_filter, mem_union]
    constructor
    · rintro ⟨h | h, he⟩
      · have := hy x h
        omega
      · exact h
    · exact fun h => ⟨Or.inr h, hz x h⟩

private theorem layerShift (Y : Finset ℕ) (t : ℕ) :
    (shift Y t).card = Y.card ∧
    total (shift Y t) = total Y + (Y.card : ℤ) * (t : ℤ) := by
  have hi : Function.Injective (fun x : ℕ => x + t) := fun _ _ h => Nat.add_right_cancel h
  constructor
  · exact Finset.card_image_of_injective _ hi
  · unfold total shift
    rw [Finset.sum_image hi.injOn]
    simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

private theorem layerAdd {Y Z : Finset ℕ} (hd : Disjoint Y Z) :
    total (Y ∪ Z) = total Y + total Z := by
  unfold total
  exact Finset.sum_union hd

private theorem layerDisj {P : Finset ℕ} (h : P ⊆ X) :
    Disjoint X (shift (X \ P) a) ∧ Disjoint (shift X c) (shift P b) := by
  constructor
  · refine Finset.disjoint_left.mpr ?_
    intro y hy hz
    obtain ⟨x, hx, he⟩ := mem_image.mp hz
    exact Finset.disjoint_left.mp KdisA (mem_union.mpr (Or.inl hy))
      (mem_image.mpr ⟨x, (mem_sdiff.mp hx).1, he⟩)
  · refine Finset.disjoint_left.mpr ?_
    intro y hy hz
    obtain ⟨x, hx, he⟩ := mem_image.mp hz
    exact Finset.disjoint_left.mp KdisB (mem_union.mpr (Or.inr hy))
      (mem_image.mpr ⟨x, h hx, he⟩)

private lemma regroup (p q r s : Prop) : (((p ∨ q) ∨ r) ∨ s) ↔ ((p ∨ r) ∨ (q ∨ s)) := by
  tauto

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem layer_sum {P : Finset ℕ} (h : P ⊆ X) :
    (∀ y ∈ layer P, y % 3 ≤ 1) ∧
    (zeroPart (layer P)).card = 430 - P.card ∧
    (onePart (layer P)).card = 215 + P.card ∧
    total (zeroPart (layer P)) = 2 * total X - total P + (215 - (P.card : ℤ)) * 5259540 ∧
    total (onePart (layer P)) = total X + total P + 215 * 5276200 + (P.card : ℤ) * 16660 := by
  have hsplit : layer P = (X ∪ shift (X \ P) a) ∪ (shift X c ∪ shift P b) := by
    ext y
    simp only [layer, K, mem_union]
    exact regroup _ _ _ _
  have h₀ : ∀ y ∈ X ∪ shift (X \ P) a, y % 3 = 0 := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · exact (geoX hy).2.2.1
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := (geoX (mem_sdiff.mp hx).1).2.2.1
      unfold a
      omega
  have h₁ : ∀ y ∈ shift X c ∪ shift P b, y % 3 = 1 := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := (geoX hx).2.2.1
      unfold c
      omega
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := (geoX (h hx)).2.2.1
      unfold b
      omega
  obtain ⟨hm, hz, ho⟩ := layerBuckets h₀ h₁
  obtain ⟨da, db⟩ := layerDisj h
  have hp : P.card ≤ 215 := by simpa only [Xcard] using Finset.card_le_card h
  have hn : (X \ P).card = 215 - P.card := by rw [card_sdiff_of_subset h, Xcard]
  have hs : total (X \ P) + total P = total X := by
    unfold total
    exact Finset.sum_sdiff h
  rw [hsplit, hz, ho]
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint da, (layerShift _ a).1, hn, Xcard]
    omega
  · rw [card_union_of_disjoint db, (layerShift X c).1, (layerShift P b).1, Xcard]
  · rw [layerAdd da, (layerShift _ a).2, hn, Nat.cast_sub hp, eq_sub_of_add_eq hs]
    norm_num [a] <;> ring
  · rw [layerAdd db, (layerShift X c).2, (layerShift P b).2, Xcard]
    norm_num [b, c] <;> ring

end GW5
