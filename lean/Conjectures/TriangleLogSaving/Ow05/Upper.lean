import Mathlib
import Conjectures.TriangleLogSaving.Ow05.Core
import Conjectures.TriangleLogSaving.Ow05.Separation
import Conjectures.TriangleLogSaving.Ow05.Tools

namespace F.Upper15
open Finset
open scoped Classical

def labels (j : ℕ) := if j < 12 then addMask j else fixMask (j - 12)

theorem paint_eq {x y : ℕ} (h : paint x = paint y) : x % 2^171 = y % 2^171 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 171
  · have ht : i ∈ D := mem_range.mpr hi
    have he : i ∈ paint x ↔ i ∈ paint y := by rw [h]
    rw [paint,paint,mem_filter,mem_filter,and_iff_right ht,and_iff_right ht] at he
    rw [decide_eq_true hi,Bool.true_and,Bool.true_and,Bool.eq_iff_iff]
    exact he
  simp [hi]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem quality :
    ∀ j ∈ List.range 15, lawWt (labels j) ≤ 85 ∧
      (∀ m ∈ lawMasks, lawWt (labels j &&& m) % 2 = 0) ∧
      (∀ i ∈ I \ L, code i % 2^171 ≠ labels j % 2^171) ∧
      (∀ k ∈ List.range 15, labels j % 2^171 = labels k % 2^171 → j = k) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem last : fixedThree = (range 3).image (fun j => paint (fixMask j)) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem layout : inserted ∪ fixedThree = (range 15).image (fun j => paint (labels j)) := by
  rw [last]
  ext C
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have hj' : j < 12 := mem_range.mp hj
      exact mem_image.mpr ⟨j,mem_range.mpr (by omega),by simp only [labels,hj',ite_true]⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have hj' : j < 3 := mem_range.mp hj
      refine mem_image.mpr ⟨j+12,mem_range.mpr (by omega),?_⟩
      simp [labels]
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hj' : j < 15 := mem_range.mp hj
    by_cases h : j < 12
    · exact mem_union_left _ (mem_image.mpr ⟨j,mem_range.mpr h,by simp [labels,h]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j-12,mem_range.mpr (by omega),by simp [labels,h]⟩)

theorem unique : Set.InjOn (fun j => paint (labels j)) (↑(range 15) : Set ℕ) := by
  intro j hj k hk he
  exact (quality j (List.mem_range.mpr (mem_range.mp hj))).2.2.2 k
    (List.mem_range.mpr (mem_range.mp hk)) (paint_eq he)

end F.Upper15

namespace F
open Finset Upper15
open scoped Classical

set_option maxRecDepth 16384 in
theorem legal15 : ∀ C ∈ inserted ∪ fixedThree, small C ∧ ok C := by
  rw [layout]
  intro C hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  obtain ⟨hs,ho,hb,_⟩ := quality j (List.mem_range.mpr (mem_range.mp hj))
  refine ⟨⟨filter_subset _ _,?_,?_⟩,?_⟩
  · intro he
    obtain ⟨i,hi,hi'⟩ := mem_image.mp he
    exact hb i hi (paint_eq (x := code i) hi')
  · rwa [lawWt_eq]
  rw [ok_iff_masks]
  intro m hm
  rw [lawMeet,Nat.even_iff]
  exact ho m hm

theorem size15 : (inserted ∪ fixedThree).card = 15 := by
  rw [layout,card_image_of_injOn Upper15.unique,card_range]

end F
